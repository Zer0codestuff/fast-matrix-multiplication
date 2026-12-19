"""One-pivot single-involution rank22 relaxation with exact sparse dual cuts."""
import argparse,glob,json
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import numpy as np
from sympy import Matrix
import z3 as Z
from fmm_involution_hk_circuit import dense_source,all_circuits

@lru_cache(maxsize=90000)
def get_space(key):
    D=Matrix(key) if key else Matrix(0,6,[])
    N=tuple(D.nullspace())
    if not N:return 0,()
    # A two by three pencil has rank max 2 on its vector space. A nonzero
    # quadratic minor stays nonzero on at least one basis vector or pair sum.
    rank=max(x.reshape(3,2).rank() for x in N)
    if rank<2 and any((x+y).reshape(3,2).rank()==2 for x,y in combinations(N,2)):rank=2
    return rank,tuple(tuple(x) for x in N)

def possible_support(A,S):
    B=tuple(A[i] for i in range(len(A)) if i not in S)
    r,N=get_space(B)
    if r==0:return 0
    return r if all(any(sum(x*y for x,y in zip(A[i],b))!=0 for b in N) for i in S) else 0

def test_case(A,C,fix,circuit,timeout=3000,slopes=False,calibration=None):
    pairs=[i for i in range(len(A)) if i not in fix];assert len(pairs)==10
    A=tuple(map(tuple,A[pairs].tolist()));C=tuple(map(tuple,C[pairs].reshape(10,2,3).transpose(0,2,1).reshape(10,6).tolist()))
    J={pairs.index(x) for x in circuit};s=Z.Tactic('sat').solver();s.set(timeout=timeout)
    K=tuple(range(10))
    n=[[Z.Bool(f'p_{side}_{i}') for i in K] for side in range(2)]
    e=[{(i,j):Z.Bool(f'e_{side}_{i}_{j}') for i,j in combinations(K,2)} for side in range(2)]
    counts=dict(cuts=[],transitivity=0);low=[[],[]];high=[[],[]]
    for side in range(2):
        for i,j,k in combinations(K,3):
            a,b,c=e[side][i,j],e[side][i,k],e[side][j,k]
            s.add(Z.Implies(Z.And(a,b),c),Z.Implies(Z.And(a,c),b),Z.Implies(Z.And(b,c),a))
        for (i,j),v in e[side].items():s.add(Z.Implies(v,Z.And(n[side][i],n[side][j])))
    def lower(side,S,r):
        low[side].append((sum(1<<i for i in S),r))
        if r==1:s.add(Z.Or(*(n[side][i] for i in S)))
        if r==2:s.add(Z.Or(*(Z.And(n[side][i],n[side][j],Z.Not(e[side][i,j])) for i,j in combinations(S,2))))
    def upper(side,S,r):
        if r<2:high[side].append((sum(1<<i for i in S),r))
        if r<0:s.add(False)
        elif r==0:s.add(*(Z.Not(n[side][i]) for i in S))
        elif r==1:
            s.add(*(Z.Implies(Z.And(n[side][i],n[side][j]),e[side][i,j]) for i,j in combinations(S,2)))
    for side,P in enumerate((A,C)):
        if get_space(P)[0]:return dict(status='unsat',reason='even columns have rank <6')
        for q in range(1,11):
            for S in combinations(K,q):
                r=possible_support(P,S)
                if not r:continue
                opp=q-max(r,len(J.intersection(S)))
                lower(side,S,r);upper(1-side,S,opp)
                if opp<=1:counts['cuts'].append([side,S,r,opp])
    if slopes:
        for side,P in enumerate((A,C)):
            labels={}
            rank1cuts=[]
            for q in range(1,11):
                for T in combinations(K,q):
                    _,B=get_space(tuple(P[i] for i in K if i not in T))
                    V=[row for v in B for row in (v[:2],v[2:4],v[4:6]) if any(vv!=0 for vv in row)]
                    if not V:continue
                    a,b=V[0]; g=next(z for z in (a,b) if z); sig=(a/g,b/g)
                    if any(a*y-b*x!=0 for x,y in V):
                        lower(side,T,2)
                    else:
                        lower(side,T,1);rank1cuts.append((T,sig))
                        for i in T:
                            if (i,sig) not in labels:labels[i,sig]=Z.Bool(f'l_{side}_{i}_{sig[0]}_{sig[1]}')
            for (i,sig),p in labels.items():s.add(Z.Implies(p,n[side][i]))
            for i in K:
                lx=[p for (j,h),p in labels.items() if j==i]
                if len(lx)>1:s.add(Z.AtMost(*lx,1))
            for (i,j),v in e[side].items():
                sL={sig:p for (k,sig),p in labels.items() if k==i};sR={sig:p for (k,sig),p in labels.items() if k==j}
                for sig,p in sL.items():
                    if sig in sR:
                        h=sR[sig]
                        s.add(Z.Implies(Z.And(p,h),v),Z.Implies(v,p==h))
                    for s2,h in sR.items():
                        if sig!=s2:s.add(Z.Implies(Z.And(p,h),Z.Not(v)))
            for T,sig in rank1cuts:
                rank2=Z.Or(*(Z.And(n[side][i],n[side][j],Z.Not(e[side][i,j])) for i,j in combinations(T,2)))
                for i in T:s.add(Z.Implies(Z.And(Z.Not(rank2),n[side][i]),labels[i,sig]))
    if calibration is not None:
        for side in range(2):
            from fractions import Fraction
            W=[[Fraction(float(x)) for x in calibration[i,side]] for i in pairs]
            for i,y in enumerate(W):s.add(n[side][i]==any(y))
            for (i,j),v in e[side].items():
                a,b=W[i],W[j]
                s.add(v==(any(a) and any(b) and a[0]*b[1]==a[1]*b[0]))
    u=s.check()
    if not slopes and calibration is None:
        d0,d1=[exact_side(low[i],high[i]) for i in range(2)]
        exact='sat' if d0['possible'] and d1['possible'] else 'unsat'
        assert (u==Z.unknown or str(u)==exact),(u,exact)
        counts['exact_support_enumeration']=[d0,d1]
    out=dict(status=str(u),cuts=counts['cuts'])
    if 'exact_support_enumeration' in counts:out['exact_support_enumeration']=counts['exact_support_enumeration']
    if u==Z.unknown:out['reason']=s.reason_unknown()
    if u==Z.sat:
        m=s.model()
        out['some_model']=[[pairs[i] for i in range(10) if Z.is_true(m.eval(n[side][i],model_completion=True))] for side in range(2)]
    return out

def indices(H):
    while H:
        b=H&(-H);yield b.bit_length()-1;H-=b

def exact_side(lower,upper):
    F=0;bad=0;Co=[];nonzero=[];two=[]
    for S,r in upper:
        if r<0:bad+=1
        elif r==0:F|=S
        else:Co.append(S)
    for S,r in lower:
        (nonzero if r==1 else two).append(S)
    def mins(B):
        B=sorted(set(B),key=int.bit_count);ret=[]
        for S in B:
            if all(T&S!=T for T in ret):ret.append(S)
        return ret
    nonzero=mins(nonzero);two=mins(two)
    H=1023^F;A=H
    answer={'possible':False,'forbidden_pins':list(indices(F)),'conflicting_rank_bounds':bad,
            'failed_cardinality':0,'failed_collinearity':0,'tested_mask_count':0}
    if bad:return answer
    while True:
        answer['tested_mask_count']+=1
        if any(not (A&S) for S in nonzero) or any((A&S).bit_count()<2 for S in two):
            answer['failed_cardinality']+=1
        else:
            c=[1<<i for i in range(10)]
            for S in Co:
                L=S&A
                if L.bit_count()<2:continue
                V=0
                for i in indices(L):V|=c[i]
                for i in indices(V):c[i]=V
            if any(not (A&S&~c[next(indices(A&S))]) for S in two):
                answer['failed_collinearity']+=1
            else:
                answer.update(possible=True,support=list(indices(A)),line_classes=sorted(set(c[i] for i in indices(A))))
                return answer
        if not A:break
        A=(A-1)&H
    return answer

def calibrate(out):
    from fmm_involution_laderman_search import internal_rows
    from fmm_involution_hk_circuit import GX,GZ,HY
    specs,_,_=internal_rows()
    R=np.array([v for _,_,v,_ in specs])
    F=tuple(i for i,s in enumerate(specs) if len(s[0])==1)
    # A/C vectors are integral or dyadic. Common factor 2 per column
    # does not change supports of dual contractions.
    A,C=(np.rint(R[:,i,J]*2).astype(int) for i,J in ((0,GX),(2,GZ)))
    assert np.array_equal(A,R[:,0,GX]*2) and np.array_equal(C,R[:,2,GZ]*2)
    B=R[:,1,HY].reshape(13,2,2)
    z=test_case(A,C,F,(),calibration=B)
    assert z['status']=='sat'
    Path(out).write_text(json.dumps(z,indent=2));print('Laderman mixed-grade anchor agrees exactly')

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--cases',type=int,default=360)
    P.add_argument('--start',type=int,default=0);P.add_argument('--slopes',action='store_true');P.add_argument('--anchor',action='store_true');a=P.parse_args()
    if a.anchor:calibrate(a.out);raise SystemExit
    names=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    out=[];i=0
    for f in names:
        A,Y,C,_=dense_source(f)
        for side,support,U,V,W,t in all_circuits(A,Y,C):
            for fix in combinations([i for i in range(12) if i not in support],2):
                k=i;i+=1
                if k<a.start:continue
                if k>=a.start+a.cases:break
                res=test_case(U,W,fix,support,slopes=a.slopes)
                out.append(dict(src=Path(f).name,side=side,support=support,fix=fix,result=res))
                if len(out)%20==0:print(len(out),sum(x['result']['status']=='unsat' for x in out),flush=True)
                Path(a.out).write_text(json.dumps(out,indent=2))
    print(len(out),sum(x['result']['status']=='unsat' for x in out))
