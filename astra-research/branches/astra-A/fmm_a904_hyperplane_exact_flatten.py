"""Look for exact linear flattening bounds in the two 3x2-input hyperplane orbits."""
import itertools,math,json
from pathlib import Path
import numpy as np
import flint
def shape(d,w):
    U=list(itertools.combinations(range(d),w));V=list(itertools.combinations(range(d),w+1))
    I={v:i for i,v in enumerate(V)}
    R=[(I[tuple(sorted(S+(j,)))],i,j,(-1)**sum(k<j for k in S))for i,S in enumerate(U)for j in range(d)if j not in S]
    return len(U),len(V),R
def flatten(T,k,Z,w):
    A=np.einsum('ijk,ri->rjk',np.moveaxis(T,k,0),Z,optimize=True)
    d,du,dv=A.shape;m,n,E=shape(d,w)
    X=np.zeros((n*du,m*dv),dtype=np.int64)
    for i,j,z,s in E:X[i*du:(i+1)*du,j*dv:(j+1)*dv]=s*A[z]
    return X
def witness(T):
    rng=np.random.default_rng(9073822);best=None
    for ax in range(3):
        q=T.shape[ax];d0=[n for i,n in enumerate(T.shape)if i!=ax]
        for d in range(3,min(9,q)+1):
            for w in range(1,d-1):
                m,n,_=shape(d,w);b=math.comb(d-1,w)
                if min(d0[0]*n,d0[1]*m)<=12*b:continue
                for it in range(15 if d<q else 1):
                    Z=np.eye(q,dtype=np.int64)if d==q else rng.integers(-2,3,(d,q))
                    A=flatten(T,ax,Z,w)
                    rank=flint.nmod_mat((A%101).tolist(),101).rank()
                    if best is None or rank*best[1]>best[0]*b:best=[rank,b,ax,d,w,Z.tolist()]
                    if rank>12*b:
                        r=flint.fmpz_mat(A.tolist()).rank()
                        assert r>=rank;return best,r
    return best,None
out=[]
for k in (1,2):
    T=np.zeros((6,9,5),dtype=np.int64)
    for r in range(3):
        T[r,3*r,0]=T[r,3*r+1,1]=T[r,3*r+2,2]=T[3+r,3*r+2,4]=1
        if k==1:T[3+r,3*r+1,3]=1
        else:T[3+r,3*r,3]=1;T[3+r,3*r+1,0]=-1
    best,r=witness(T);print(k,best[:5]if best else None,r,flush=True)
    out.append(dict(functional_rank=k,witness=best,rational=r))
with Path('FMM-A904-hyperplane-exact-flatten.json').open('x') as f:
    json.dump(out,f,indent=2);f.write('\n')
