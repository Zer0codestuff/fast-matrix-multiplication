"""Certified modular Koszul lower bounds for the exact noncyclic twelve-product target."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Rational
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
P.add_argument('--points',default='0,0,0,0;1,1,1,1;-1,-1,-1,-1;2,3,5,1/30;2,2,2,1/8;1,-1,1,-1')
P.add_argument('--projections',type=int,default=6)
a=P.parse_args();p=a.prime
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
U=V[11:15,1,:8]
A=np.einsum('ia,ib,ic->abc',V[11:,0,:8],V[11:,1,:8],V[11:,2,:8])
def coords(s):
 f=Rational(s);return (int(f.p)*pow(int(f.q),-1,p))%p
def target(t):
 T=A.copy()
 for x,u in zip(t,U):T=(T-x*np.einsum('i,j,k->ijk',u,u,u))%p
 return T
def kosz(T,d):
 m,b,c=T.shape;J=list(combinations(range(m),d));K={z:i for i,z in enumerate(combinations(range(m),d+1))}
 X=np.zeros((len(K)*c,len(J)*b),dtype=np.int64)
 for j,u in enumerate(J):
    for i in range(m):
        if i in u:continue
        k=K[tuple(sorted(u+(i,)))]
        X[k*c:k*c+c,j*b:j*b+b]=(-1)**sum(v<i for v in u)*T[i].T
 return X%p
def rank(X):
 X=X.copy()%p;r=0
 for j in range(X.shape[1]):
    ids=np.flatnonzero(X[r:,j])
    if len(ids)==0:continue
    i=r+ids[0];X[[i,r],j:]=X[[r,i],j:]
    v=X[r,j:]*pow(int(X[r,j]),-1,p)%p
    X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*v[None,:])%p
    r+=1
    if r==X.shape[0]:break
 return r
rng=np.random.default_rng(145)
Ls=[np.eye(8,dtype=np.int64)[:7]]+[rng.integers(-2,3,size=(7,8),dtype=np.int64) for _ in range(a.projections)]
results=[]
for s in a.points.split(';'):
 q=list(map(coords,s.split(',')));T=target(q)
 R0=rank(kosz(T,3));Rs=[rank(kosz(np.einsum('ia,abc->ibc',L,T),3)) for L in Ls]
 row=dict(point=s,full_rank=R0,full_bound_per_term=35,projected_ranks=Rs,projected_bound_per_term=20)
 results.append(row);print(row,flush=True)
 Path(a.out).write_text(json.dumps(dict(prime=p,projection_matrices=[L.tolist() for L in Ls],results=results),indent=2))
