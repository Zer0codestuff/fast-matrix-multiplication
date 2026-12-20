"""One fixed repeated-label 162-minor for crown9 and all positive integer weights."""
from itertools import product,combinations
from random import Random
from pathlib import Path
from flint import nmod_mat,fmpz_mat,fmpz_poly,fmpq_poly
import json,time,sys
def build(l,seed,groups):
    rr=Random(seed);N=2*l;X=[[rr.randrange(-5,6)for _ in range(N)]for _ in range(5)]
    for R in X:
        for U in groups:
            for i in U[1:]:R[i]=R[U[0]];R[l+i]=R[l+U[0]]
    A=list(combinations(range(5),2));B=list(combinations(range(5),3));J={U:i for i,U in enumerate(B)}
    G=[[0]*(10*N)for _ in range(10*N)];H=[r[:]for r in G]
    def insert(Y,i,j,k,w):
        for t,V in enumerate(A):
            for a in range(5):
                if a in V:continue
                U=tuple(sorted((a,*V)));s=(-1)**U.index(a);Y[J[U]*N+k][t*N+j]+=s*w*X[a][i]
    for i in range(N):insert(G,i,i,i,l-1);insert(H,i,i,i,1)
    for i,j in product(range(l),repeat=2):
        if i==j:continue
        X0=(i,i,l+j);Y0=(i,l+j,l+j)
        for k in range(3):insert(G,X0[k],X0[(k+1)%3],X0[(k+2)%3],1);insert(G,Y0[k],Y0[(k+1)%3],Y0[(k+2)%3],1)
    return G,H,X

if __name__=='__main__':
 for l in range(4,17):
  groups=[[],[[0,1]],[[0,1,2]],[[0,1],[2,3]],[[0,1,2,3]],[[0,1],[2,3],[4,5]]]
  for s in groups:
   if any(i>=l for q in s for i in q):continue
   n=[]
   G,H,X=build(l,129085,s)
   for p in (0,1,2,11,101):
    A=[[a+p*b for a,b in zip(u,v)]for u,v in zip(G,H)]
    n.append(nmod_mat(A,65521).rank())
   print(l,s,n,flush=True)
