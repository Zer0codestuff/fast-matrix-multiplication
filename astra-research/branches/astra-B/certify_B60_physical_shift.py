"""Lift the low-support physical shifts explaining the dense B60+E pivots."""
from pathlib import Path
from functools import lru_cache as memo
from itertools import product
from collections import Counter
import json,sys,time
from sympy import Matrix, sympify, Poly, QQ, Symbol

HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from certify_B1_postmerge_symbolic import setup_B,gauge
from scout_B1_pair_orbit_kernels import data
from finite_e20_d13_orbit_kernel import marked
from five_cut_symbolic import K,m,one,zero,vs,eval_at
from complete_fmm_crop import diff


def key(t):return t[0],tuple(t[1]),t[2]
def oracle():
    A=json.load(open(E/'E20-B1-symbolic-extra-pair-kernels.json'))['relations']
    A += [json.load(open(E/f'E20-B1-symbolic-extra-pair-kernel-{x}.json')) for x in ('j1-index2','j2-index0')]
    Q=json.load(open(E/'E20-B1-symbolic-compatibility.json'))
    todo=[]
    for j,L0 in ((1,Q['first_axis_pivots']),(2,[Q['other_axis']])):
        L=[key(t) for t in L0];C=[{key(t):sympify(w) for t,w in R['raw_weight_absorbed_relation']} for R in A if R['mode']==j]
        G=Matrix([[C1.get(t,0) for t in L] for C1 in C]).inv()
        D={t:tuple(K.from_expr(-sum(G[l,k]*R.get(t,0) for k,R in enumerate(C))) for l in range(len(C)))
           for t in set().union(*C)-set(L)}
        todo.append((j,L,D))
    return todo

def ship(d=19):
    s,T,O,W,tag,S=data(d)
    R={marked(t,d,0)[0] for t in tag}
    print('symbolic test source orbits',len(R),flush=True)
    return R

def role(T):
    return len(vs(*T[1]))

def main(cost_priority=False):
    H=ship();C=setup_B();start=time.monotonic();records=[]
    for j,L,D in oracle():
        label='COST-PRIORITY' if cost_priority else 'PROJECTION'
        guess=json.load(open(HERE/f'B60-PIVOT-QUOTIENT-{label}-d19-mode{j}.json'))['best']
        support=[tuple(tuple(a) for a in t) for t,w in guess['guesses']]
        expected_residual={key(t) for t,n,r in guess['residuals']}
        n=len(support);deg=Counter(len(vs(u[1],v[1])) for u,v in support);assert max(deg)<=1
        H0=H-set(L)
        # Later C elimination follows B; discarded B pivots need no C update.
        if j==2:H0={t for t in H0 if not (t[0]=='boundary' and ((t[1],t[2]) in (((0,),12),((1,),8),((1,),11))))}
        @memo(None)
        def row(T,k):
            u,v=support[k]
            if u[1]<6 and v[1]<6:return C(j,T,u,v)
            a=vs(*T[1]);b=max(a,default=5)+1
            def val(i):
                return C(j,T,(u[0],i if u[1]>=6 else u[1]),(v[0],i if v[1]>=6 else v[1]))
            return sum((val(i) for i in a),zero)+(m-len(a))*val(b)
        def target(T):
            z=D.get(T)
            return z[0] if z else zero
        B={}
        def impose(T):
            r={k:w for k in range(n) if (w:=row(T,k))};rhs=target(T)
            while r:
                k=min(r);a=r[k]
                if k not in B:B[k]=({u:v/a for u,v in r.items()},rhs/a);return 1
                Q,b=B[k];r=diff(r,Q,a);rhs-=a*b
            return -1 if rhs else 0
        for t in sorted(H0,key=lambda t:(-role(t),t in expected_residual,t)):
            if len(B)==n:break
            if t in expected_residual:continue
            val=impose(t)
            assert val>=0,(j,t,val)
        X={}
        for i,(q,rhs) in sorted(B.items(),reverse=True):
            z=rhs-sum((x*X.get(k,zero) for k,x in q.items() if k!=i),zero)
            if z:X[i]=z
        print('physical shift',j,len(B),len(X),round(time.monotonic()-start,1),flush=True)
        result=[];hist=Counter();denoms=set();residual_support=0
        for i,Y in X.items():denoms.add(Y.denom)
        for t in sorted(H0):
            r=target(t)-sum((a*row(t,i) for i,a in X.items()),zero)
            if not r:continue
            assert role(t)<=1,(j,t,r)
            denoms.add(r.denom);hist[role(t)]+=1;result.append((t,str(r)))
            x=eval_at(r,13)
            if x:residual_support+=(13 if role(t) else 1)
        assert not {p for q in denoms for p in Poly(q.as_expr(),Symbol('m'),domain=QQ).ground_roots() if p.q==1 and p>=7}
        desc=dict(mode=j,physical_orbits=[(support[i],str(a)) for i,a in sorted(X.items())],
                  initial_support_profile=dict(deg),residuals=result,histogram=dict(hist),
                  residual_concrete_d19=residual_support,domain='integer d>=13',symbolic_rows_verified=len(H0),
                  denominator_polynomials=sorted(str(q) for q in denoms))
        records.append(desc)
        (HERE/('B60-E-PHYSICAL-SHIFT-QM'+('-cost-priority' if cost_priority else '')+'.json')).write_text(json.dumps(records,indent=2)+'\n')
        print('symbolic residuals',j,hist,'d19',residual_support,'secs',round(time.monotonic()-start,1),flush=True)

if __name__=='__main__':main('--cost-priority' in sys.argv)
