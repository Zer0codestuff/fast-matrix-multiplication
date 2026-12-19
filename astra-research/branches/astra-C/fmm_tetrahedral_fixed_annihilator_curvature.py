"""Find an exact universal noncommutation witness on ann(U_i) in the tetrahedral slice."""
from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix, ilcm
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
a=P.parse_args();p=a.prime
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()]
U=V[11:15]
Ts=np.array([T0]+[sum(np.einsum('i,j,k->ijk',*(U[m][z] for z in q)) for q in set(permutations(k)))
  for m in range(1,4) for k in combinations_with_replacement(range(3),3)],dtype=np.int64)
A=np.array([[int(v) for v in x*ilcm(*(q.q for q in x))] for x in Matrix(U[0].tolist()).nullspace()],dtype=np.int64)
L=np.einsum('ia,sabc->sibc',A,Ts)
X=list(combinations(range(6),2));J=list(combinations(range(9),2))
P0=np.array([(i,j,k,l) for (i,j),(k,l) in product(X,J)])
i,j,k,l=P0.T
def cur(A,C):
    return np.sum((A[i,k]@B)*C[j,l],axis=1)-np.sum((A[j,k]@B)*C[i,l],axis=1)
V0=cur(L[0],L[0]);Q=[]
for i0,j0 in combinations_with_replacement(range(31),2):
    if i0==j0==0:continue
    M=cur(L[i0],L[j0])
    if i0!=j0:M+=cur(L[j0],L[i0])
    Q.append(M)
D=np.array(Q,dtype=np.int64)
W={};selected=[]
for ii,row in enumerate(D):
    R=row.copy()%p
    for jj,S in W.items():R=(R-R[jj]*S)%p
    Q=np.flatnonzero(R)
    if len(Q):
        jj=int(Q[0]);W[jj]=R*pow(int(R[jj]),-1,p)%p;selected.append(ii)
R=V0.copy()%p
for j,S in W.items():R=(R-R[j]*S)%p
out=dict(prime=p,rank_mod_prime=len(W),constant_outside_mod_prime=bool(np.any(R)),rows=D.shape[0],columns=D.shape[1],ann_basis=A.tolist())
print({k:v for k,v in out.items() if k!='ann_basis'},flush=True)
if out['constant_outside_mod_prime']:
    K=Matrix(D[selected][:,list(W)].tolist())
    print('start exact',K.shape,flush=True)
    j=next(z for z in np.flatnonzero(R) if z not in W)
    u=K.inv()*Matrix(D[selected,j].tolist())
    w=Matrix(np.zeros(D.shape[1],dtype=int).tolist())
    for i,v in zip(W,u):w[i]=-v
    w[j]=1
    check=Matrix(D.tolist())*w
    z=(Matrix(V0.tolist()).T*w)[0]
    if check==Matrix.zeros(D.shape[0],1) and z:
        out.update(exact_witness=[(P0[i].tolist(),str(v)) for i,v in enumerate(w) if v],constant=str(z))
Path(a.out).write_text(json.dumps(out,indent=2))
