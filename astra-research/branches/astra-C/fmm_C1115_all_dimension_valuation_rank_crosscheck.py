"""Cross-check C1111 by modular echelon: full rank lower over Q,
and pair-incidence exact kernel upper. No floating point."""
import json
from itertools import combinations
import numpy as np

def dim(d,prime=1009):
    m=d-1;n=2*d-1
    ids=tuple(range(n)); ss=list(combinations(ids,m)); pp=list(combinations(ids,2))
    loc={I:i for i,I in enumerate(ss)}; lp={P:i for i,P in enumerate(pp)}
    B=np.zeros((len(ss),len(pp)),dtype=np.int64)
    for i,I in enumerate(ss):
        for P in combinations(I,2):B[i,lp[P]]=1
    def normal(A):
        A=A.copy()%prime
        r=0
        for c in range(A.shape[1]):
            nz=np.flatnonzero(A[r:,c])
            if not len(nz):continue
            u=r+int(nz[0])
            A[[r,u]]=A[[u,r]]
            A[r]=(A[r]*pow(int(A[r,c]),-1,prime))%prime
            use=r+1+np.flatnonzero(A[r+1:,c])
            A[use]=(A[use]-A[use,c,None]*A[r,None,:])%prime
            r+=1
        return r
    rows=[]
    for k in ids:
        base=None
        for I in ss:
            if k in I:continue
            H=tuple(x for x in ids if x!=k and x not in I)
            v=np.zeros(len(ss),dtype=np.int64)
            v[loc[I]]+=m-2;v[loc[H]]+=m-2
            for T in (I,H):
                for i in T:v[loc[tuple(sorted((set(T)-{i})|{k}))]]-=1
            if base is None:base=v
            else:rows.append(v-base)
    R=np.array(rows)
    assert not np.any(R@B)
    r=normal(R);b=normal(B)
    assert b==len(pp) and r+b==len(ss)
    return dict(d=d,N=n,triplegeneral=len(ss),pairbasis=len(pp),constraints=len(R),modular_rank=r,modular_pairbasis_rank=b,prime=prime)

stats=[dim(d) for d in (3,4,5,6)]
print(json.dumps(stats,indent=2))
with open('C-FMM-1115-ALL-DIMENSION-VALUATION-CONTROLS.json','w') as f:json.dump(stats,f,indent=2)
