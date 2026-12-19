"""Consequence of the forced K-chart in all modes by cyclicity: 8 disjoint blocks."""
from itertools import product,combinations
from sympy import Matrix
from pathlib import Path
import math,json,sys,argparse
import numpy as np
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--tries',type=int,default=5);a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_Ballard_split_reallocation_uniform import matrix,mrank,make,cases
T,B=make(cases[4][0],0,1)
K=[2,6];V=[0,1,3,5,7]
graph=[[-1,0],[0,0],[0,1],[0,-1],[0,-1]]
A=np.eye(8,dtype=np.int64)[K+V]
A[2:,K]=-np.array(graph,dtype=np.int64)
S=np.einsum('ai,bj,ck,ijk->abc',A,A,A,T)
rng=np.random.default_rng(216)
R={}
for J in product(range(2),repeat=3):
    ii=tuple(range(0,2) if c else range(2,7) for c in J)
    C=S[np.ix_(*ii)];n=[]
    for j in range(3):
        F=np.moveaxis(C,j,0).reshape((C.shape[j],-1))
        n.append(Matrix(F.tolist()).rank())
    r=max(n);w=None
    for m in range(3):
        H=np.moveaxis(C,m,0)
        for d in (3,5):
            if d>H.shape[0]:continue
            for i in range(a.tries if d<H.shape[0] else 1):
                Q=rng.integers(-2,3,(d,H.shape[0]),dtype=np.int64) if d<H.shape[0] else np.eye(d,dtype=np.int64)
                Y=np.einsum('ia,abc->ibc',Q,H)
                p=(d-1)//2;u=mrank(matrix(Y,(),tuple(range(d)),True,p))
                g=math.ceil(u/math.comb(d-1,p))
                if g>r:r=g;w=[m,d,p,Q.tolist(),u]
    R[''.join(map(str,J))]=dict(flatten=n,lower=r,witness=w,block=C.tolist())
    print(J,n,r,w,flush=True)
B1=sum(x['lower'] for x in R.values())
print('total',B1)
Path(a.out).write_text(json.dumps(dict(blocks=R,projection=A.tolist(),lower=B1),default=int,indent=2))
