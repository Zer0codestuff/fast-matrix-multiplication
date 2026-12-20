"""Small coefficient-independent duplicate-label equations as degree-three bounds."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement
from flint import nmod_mat
import numpy as np
import sys,json,time
p=65521
def make(l,variant,g):
    N=2*l;Q=list(combinations_with_replacement(range(N),2));J={v:i for i,v in enumerate(Q)};U=[]
    def mul(i,j,k,R):
        D={}
        for q,a in R:
            x,y=J[tuple(sorted((i,q)))],J[tuple(sorted((j,q)))]
            D[x]=D.get(x,0)+k*a;D[y]=D.get(y,0)-k*a
        return D
    def add(*D):
        X=[0]*len(Q)
        for R in D:
            for i,a in R.items():X[i]=(X[i]+a)%p
        return X
    for i,j in combinations(range(l),2):
        a,b=i+l,j+l;O=[k for k in range(l)if k not in (i,j)]
        for k in O:
            c=k+l
            X=[mul(i,j,1,[(k,1)]),mul(a,b,1,[(c,1)])];U.extend(add(R)for R in X)
            if variant>=1:
                U.append(add(mul(a,b,1,[(k,1)]),mul(i,j,1,[(a,1),(b,1),(c,-1)])))
                U.append(add(mul(i,j,1,[(c,1)]),mul(a,b,1,[(i,1),(j,1),(k,-1)])))
            if variant>=2:
                for m in O:
                    if m<=k:continue
                    U.append(add(mul(i,j,1,[(k+l,1),(m+l,-1)])));U.append(add(mul(a,b,1,[(k,1),(m,-1)])))
            if variant>=3:
                U.append(add(mul(i,j,1,[(a,1),(b,1),(i,-1),(j,-1),(c,g-2)])))
                U.append(add(mul(a,b,1,[(i,1),(j,1),(a,-1),(b,-1),(k,g-2)])))
            if variant>=4:
                U.append(add(mul(a,b,1,[(a,1),(b,1),(k,1-g)]),mul(i,j,-1,[(c,1)])))
                U.append(add(mul(i,j,1,[(i,1),(j,1),(c,1-g)]),mul(a,b,-1,[(k,1)])))
    M,r=nmod_mat(U,p).rref();V=np.array(M.tolist(),dtype=np.int64)[:r]
    return Q,V
def run(l):
    n=2*l;B=list(combinations_with_replacement(range(n),3));P={u:i for i,u in enumerate(B)};W=[];tt=time.monotonic()
    for v in range(5):
        Q,V=make(l,v,l+1)
        R=np.zeros((len(V)*n,len(B)),dtype=np.int64)
        for k in range(n):
            col=[P[tuple(sorted((*u,k)))]for u in Q];R[k*len(V):(k+1)*len(V),col]=V
        s=nmod_mat(R.tolist(),p).rank()
        E=dict(l=l,variant=v,quadratic_rank=len(V),cubic_dim=len(B)-s,cubic_rank=s,p=p)
        W.append(E);print(E,time.monotonic()-tt,flush=True)
    Path(f'B-E35-CROWN{l}-WEIGHTED-CONSTANT-LOCAL-HILBERT.json').write_text(json.dumps(W,indent=2)+chr(10))
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 9)
