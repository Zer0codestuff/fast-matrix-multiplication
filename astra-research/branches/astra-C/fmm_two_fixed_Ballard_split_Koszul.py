"""Audit the two independent T1/T2 targets of Remark 5.5 and their exact border lower bounds."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
a=P.parse_args();p=a.prime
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
F,U=seed()
def pack(F,U):
 T=np.einsum('ia,ib,ic->abc',F,F,F)
 for j in range(3):
    q=np.roll(U,j,axis=1);T+=np.einsum('ia,ib,ic->abc',q[:,0],q[:,1],q[:,2])
 return T
E=np.zeros((0,9),dtype=np.int64)
T1=pack(F,U[:3]);T2=pack(E,U[3:])
G=np.array([[1,1,1],[1,1,0],[1,0,0]],dtype=int);Gi=np.array(Matrix(G).inv(),dtype=int)
O=dict(prime=p,reflection={})
for side,A,B in (('direct',G,Gi),('inverse',Gi,G)):
 fn=lambda v:(A@v.reshape(3,3).T@B).ravel()
 for i,FF,W in ((0,F,U[:3]),(1,E,U[3:])):
    U0=np.array([[fn(y) for y in row[::-1]] for row in W]);F0=np.array([fn(x) for x in FF]).reshape(-1,9)
    O['reflection'][f'{side}-T{i+1}']=bool(np.array_equal(pack(F0,U0),(T1,T2)[i]))
rng=np.random.default_rng(188)
for i,T in enumerate((T1,T2)):
    J=Matrix(T.reshape(9,81).tolist()).T.rref()[1]
    W=T[np.ix_(J,J,J)]
    r0=rank(kosz(W,3))
    Ls=[rng.integers(-2,3,size=(7,8),dtype=np.int64) for _ in range(6)]
    rs=[rank(kosz(np.einsum('ia,abc->ibc',L,W),3)) for L in Ls]
    O[f'T{i+1}']=dict(axes=list(J),full_Koszul_rank=r0,projected_ranks=rs,
                      projection_matrices=[L.tolist() for L in Ls])
print({k:v if k in ('prime','reflection') else {r:s for r,s in v.items() if not r.startswith('projection_')} for k,v in O.items()})
Path(a.out).write_text(json.dumps(O,indent=2))
