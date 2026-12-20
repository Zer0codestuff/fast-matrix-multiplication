"""One fixed repeated-label 162-minor for crown9 and all positive integer weights."""
from itertools import product,combinations
from random import Random
from pathlib import Path
from flint import nmod_mat,fmpz_mat,fmpz_poly,fmpq_poly
import json,time,sys
def build(l,seed,groups,q):
    rr=Random(seed);N=2*l;X=[[rr.randrange(-5,6)for _ in range(N)]for _ in range(q)]
    for R in X:
        for U in groups:
            for i in U[1:]:R[i]=R[U[0]];R[l+i]=R[l+U[0]]
    A=list(combinations(range(q),(q-1)//2));B=list(combinations(range(q),(q-1)//2+1));J={U:i for i,U in enumerate(B)}
    G=[[0]*(len(A)*N)for _ in range(len(B)*N)];H=[r[:]for r in G]
    def insert(Y,i,j,k,w):
        for t,V in enumerate(A):
            for a in range(q):
                if a in V:continue
                U=tuple(sorted((a,*V)));s=(-1)**U.index(a);Y[J[U]*N+k][t*N+j]+=s*w*X[a][i]
    for i in range(N):insert(G,i,i,i,l-1);insert(H,i,i,i,1)
    for i,j in product(range(l),repeat=2):
        if i==j:continue
        X0=(i,i,l+j);Y0=(i,l+j,l+j)
        for k in range(3):insert(G,X0[k],X0[(k+1)%3],X0[(k+2)%3],1);insert(G,Y0[k],Y0[(k+1)%3],Y0[(k+2)%3],1)
    return G,H,X


if __name__=='__main__':
 from math import comb
 import sys
 for l in map(int,sys.argv[1:]):
  for q in (4,6,8):
   G,H,X=build(l,129085,[],q)
   A=[[a+b for a,b in zip(u,v)]for u,v in zip(G,H)]
   p=65521;r=nmod_mat(A,p).rank(); del G,H,A
   w=comb(q-1,(q-1)//2)
   print(l,q,r,w,(r+w-1)//w,'short r=3l+1',w*(3*l+1)-r,flush=True)
