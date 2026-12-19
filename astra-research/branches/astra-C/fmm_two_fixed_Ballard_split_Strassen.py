"""Exact Strassen commutator lower bound for the T1 and T2 subproblems."""
from itertools import product
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
a=P.parse_args();p=a.prime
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
def inv(X):
 Z=np.hstack((X.copy(),np.eye(len(X),dtype=np.int64)))%p
 for i in range(len(X)):
    ids=np.flatnonzero(Z[i:,i])
    if not len(ids):return None
    j=ids[0]+i;Z[[i,j]]=Z[[j,i]]
    Z[i]=Z[i]*pow(int(Z[i,i]),-1,p)%p
    for j in range(len(X)):
        if j!=i:Z[j]=(Z[j]-Z[j,i]*Z[i])%p
 return Z[:,len(X):]
F,U=seed()
def pack(F,U):
 T=np.einsum('ia,ib,ic->abc',F,F,F)
 for j in range(3):
    q=np.roll(U,j,axis=1);T+=np.einsum('ia,ib,ic->abc',q[:,0],q[:,1],q[:,2])
 return T
E=np.zeros((0,9),dtype=np.int64)
T1=pack(F,U[:3]);T2=pack(E,U[3:])
rng=np.random.default_rng(190);O={}
for idx,T in enumerate((T1,T2)):
    J=Matrix(T.reshape(9,81).tolist()).T.rref()[1]
    W=T[np.ix_(J,J,J)]
    r0=0;z=None
    for _ in range(30):
        x,y,v=rng.integers(-4,5,size=(3,8),dtype=np.int64)
        A,B,C=(np.einsum('i,ijk->jk',q,W)%p for q in (x,y,v))
        Z=inv(A)
        if Z is None:continue
        N=(B@Z@C-C@Z@B)%p
        r=rank(N)
        if r>r0:
            r0=r;z=dict(x=x.tolist(),y=y.tolist(),z=v.tolist(),A=A.tolist(),inverse=Z.tolist(),commutator=N.tolist())
        if r0>=2*((idx+11)-8):break
    O[f'T{idx+1}']=dict(axes=list(J),rank_commutator=r0,border_lower_bound=8+(r0+1)//2,point=z)
    print(idx+1,r0,O[f'T{idx+1}']['border_lower_bound'],flush=True)
Path(a.out).write_text(json.dumps(dict(prime=p,results=O),indent=2))
