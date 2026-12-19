"""Exact F3 completion of fixed HK external dictionaries, via quadratic signed SAT."""
import argparse,glob,json
from functools import reduce
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
import z3 as Z
from fmm_involution_hk_circuit import GX,HX,GY,HY,GZ,HZ,TRUTH
from fmm_involution_hk_new_prefixes import prefix

def f3(q):
    p=Q(q);return p.numerator*pow(p.denominator,-1,3)%3

def solve(A,Y,C,t,fix,timeout,anchor=None):
    a0,y0,c0,t0=(np.vectorize(f3)(x.astype(object)).astype(int) for x in (A,Y,C,t))
    pairs=[i for i in range(len(t)) if i not in fix]
    AA,YY,CC,TT=(x[pairs] for x in (a0,y0,c0,t0));assert len(pairs)==10
    S=Z.Tactic('sat').solver();S.set(timeout=timeout)
    shape=((10,3),(10,3),(10,4)); P={};N={}
    for f,(r,c) in enumerate(shape):
        for i,j in product(range(r),range(c)):
            k=(f,i,j);P[k]=Z.Bool(f'p_{f}_{i}_{j}');N[k]=Z.Bool(f'n_{f}_{i}_{j}')
            S.add(Z.Not(Z.And(P[k],N[k])))
    H={k:Z.Or(P[k],N[k]) for k in P}
    if anchor is not None:
        for (f,i,j),p in P.items():
            v=f3(anchor[f][i,j]);S.add(p==(v==1),N[f,i,j]==(v==2))
    else:
        for i in range(10):
            K=[(f,i,j) for f,c in ((0,3),(1,3),(2,4)) for j in range(c)]
            for j,k in enumerate(K):S.add(Z.Implies(N[k],Z.Or(*(H[v] for v in K[:j]))))
    XX={}
    def prod2(a,b):
        k=tuple(sorted((a,b)))
        if k not in XX:
            g=Z.And(H[a],H[b]);n=Z.Xor(N[a],N[b])
            XX[k]=Z.And(g,Z.Not(n)),Z.And(g,n)
        return XX[k]
    def mod(q,d):
        terms=[]
        for f,i,a,g,j,b,c in q:
            if c%3:
                u,v=prod2((f,i,a),(g,j,b))
                if c%3==2:u,v=v,u
                terms.extend((u,Z.Not(v)))
        n=len(terms)//2
        if not n:
            if d%3:S.add(False)
            return
        S.add(Z.Or(*(Z.PbEq([(v,1) for v in terms],r) for r in range((n+d)%3,2*n+1,3))))
    for a,b,c in product(range(6),range(4),range(3)):
        mod([(1,i,c,2,i,b,int(AA[i,a])) for i in range(10)],int(TRUTH[GX[a],HY[b],HZ[c]]))
    for a,b,c in product(range(3),range(4),range(6)):
        mod([(0,i,a,2,i,b,int(CC[i,c])) for i in range(10)],int(TRUTH[HX[a],HY[b],GZ[c]]))
    for a,c in product(range(3),repeat=2):
        mod([(0,i,a,1,i,c,int(TT[i])) for i in range(10)],int(a==c))
        for b in range(4):
            q=[(0,i,a,1,i,c,int(YY[i,b])) for i in range(10)]
            if a!=c:mod(q,0)
            elif a:
                q.extend((0,i,0,1,i,0,-int(YY[i,b])) for i in range(10))
                mod(q,0)
    u=S.check();o=dict(status=str(u));n=len(t)
    if u==Z.unknown:o['reason']=S.reason_unknown()
    if u==Z.sat:
        M=S.model();get=lambda x:int(Z.is_true(M.eval(x,model_completion=True)))
        p,q,w=(np.array([[get(P[f,i,j])-get(N[f,i,j]) for j in range(c)] for i in range(10)]) for f,(_,c) in enumerate(shape))
        lam=-np.einsum('i,ib->b',p[:,0]*q[:,0],YY)
        out=np.zeros((n,3,9),dtype=int)
        out[:,0,GX],out[:,1,GY],out[:,2,GZ]=a0,np.column_stack((y0+np.outer(t0,lam),t0)),c0
        out[pairs[:,None] if isinstance(pairs,np.ndarray) else np.array(pairs)[:,None],0,HX]=p
        out[np.array(pairs)[:,None],1,HY]=w
        out[np.array(pairs)[:,None],2,HZ]=q
        sgn=np.ones((3,9),dtype=int);sgn[0,HX]=sgn[1,HY]=sgn[2,HZ]=-1
        H0=np.zeros((9,9,9),dtype=int)
        for i in range(n):
            if i not in fix:out[i,1]*=2
            for z in (out[i],out[i]*sgn) if i not in fix else (out[i],):
                x,y,z=z; H0+=x[:,None,None]*y[None,:,None]*z[None,None,:]
        assert np.array_equal(H0%3,TRUTH),(H0-TRUTH).nonzero()
        o.update(exact_729=True,coefficients=(out%3).tolist())
    return o

def calibration(ms):
    from fmm_involution_laderman_search import internal_rows
    O=internal_rows()[0];M=np.vectorize(lambda v:Q(float(v)),otypes=[object])(np.array([v for _,_,v,_ in O]))
    F=[i for i,sp in enumerate(O) if len(sp[0])==1];pairs=[i for i in range(13) if i not in F]
    M[pairs,1,:]*=2
    P=[M[pairs,0][:,HX],M[pairs,2][:,HZ],M[pairs,1][:,HY]]
    return solve(M[:,0,GX],M[:,1,GY[:4]],M[:,2,GZ],M[:,1,8],F,ms,P)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--ms',type=int,default=30000)
    P.add_argument('--anchor',action='store_true');P.add_argument('--start',type=int,default=0);P.add_argument('--cases',type=int,default=10);a=P.parse_args()
    F=Path(a.out)
    if a.anchor:
        r=calibration(a.ms);F.write_text(json.dumps(r,indent=2));print(r['status']);assert r['status']=='sat';raise SystemExit
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for d in json.loads(Path(f).read_text()):segre[d['id']]=d
    data=json.loads(Path('C-FMM-80-HK-coalesced-all-contraction-dimensions.json').read_text())
    o=[];n=0
    for d in data:
        if not d['remaining']:continue
        i,j=d['id'],d['rect'];g=segre[i]['rectangles'][j]
        A,Y,C=(np.array([[Q(x) for x in r] for r in base[i][k]],dtype=object) for k in ('A','Y','C'))
        for u,v in [(1,1),(2,1)]:
            p=prefix(A,Y,C,g,d['Aindices'],d['Cindices'],u,v,d['fix'],d['basis'])
            if p is None:continue
            k=n;n+=1
            if k<a.start:continue
            if k>=a.start+a.cases:break
            sp,sy,sc,ts,F0=p
            if sum(f3(w)!=0 for w in ts)!=4:continue
            r=solve(sp,sy,sc,ts,d['fix'],a.ms)
            o.append(dict(id=i,rect=j,fix=d['fix'],ratio=u,result=r))
            print(i,j,d['fix'],u,r['status'],flush=True)
            F.write_text(json.dumps(o,indent=2))
