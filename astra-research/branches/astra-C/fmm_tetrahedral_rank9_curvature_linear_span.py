"""Look for a universal degree-two curvature relation ruling out a rank-nine cubic residual."""
from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
P.add_argument('--exact',action='store_true');a=P.parse_args();p=a.prime
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()]
U=V[11:15]
Ts=np.array([T0]+[sum(np.einsum('i,j,k->ijk',*(U[m][z] for z in q)) for q in set(permutations(k)))
  for m in range(4) for k in combinations_with_replacement(range(3),3)],dtype=np.int64)
J=list(combinations(range(9),2))
P0=np.array([(i,j,k,l) for (i,j),(k,l) in combinations_with_replacement(J,2)])
i,j,k,l=P0.T
def coeff(A,C):
    return np.einsum('km,kj->k',A[i,k]@B,C[j,l])-np.einsum('km,km->k',A[j,k]@B,C[i,l])
def cur(A,C):
    return np.sum((A[i,k]@B)*C[j,l],axis=1)-np.sum((A[j,k]@B)*C[i,l],axis=1)
V0=cur(T0,T0)
O=[]
for a0,b0 in combinations_with_replacement(range(41),2):
    if (a0,b0)==(0,0):continue
    M=cur(Ts[a0],Ts[b0])
    if a0!=b0:M+=cur(Ts[b0],Ts[a0])
    O.append(M)
D=np.array(O,dtype=np.int64)
W={};selected=[]
for i,row in enumerate(D):
    R=row.copy()%p
    for j,S in W.items():R=(R-R[j]*S)%p
    Q=np.flatnonzero(R)
    if len(Q):
        j=int(Q[0]);W[j]=R*pow(int(R[j]),-1,p)%p;selected.append(i)
R=V0.copy()%p
for j,S in W.items():R=(R-R[j]*S)%p
out=dict(prime=p,rank_mod_prime=len(W),constant_outside_mod_prime=bool(np.any(R)),rows=D.shape[0],columns=D.shape[1])
print(out,flush=True)
if out['constant_outside_mod_prime'] or a.exact:
    K=Matrix(D[selected][:,list(W)].tolist())
    print('start exact',K.shape,flush=True)
    if out['constant_outside_mod_prime']:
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
