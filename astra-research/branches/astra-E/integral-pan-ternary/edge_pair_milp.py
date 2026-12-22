#!/usr/bin/env python3
"""Exploratory 4x4x4 signed packet feasibility with row-conflict masks."""
from itertools import product
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.optimize import milp, Bounds, LinearConstraint
import json,sys
def main():
 s=int(sys.argv[1]);cap=int(sys.argv[2]);sec=float(sys.argv[3])
 # Coordinates x=S_ij left directed, y=S_ji, p=D_i, q=D_j.
 L=[A for A in product((-1,0,1),repeat=4)
    if any(A)and next(v for v in A if v)==1 and A[0]*A[2]<=0 and A[1]*A[3]<=0]
 X=np.array(L,dtype=np.int8);N=len(L)
 F=np.einsum('ai,bj,ck->ijkabc',X,X,X).reshape(64,N**3)
 G=sparse.csr_array(np.concatenate([F,-F],axis=1),dtype=np.float64)
 d=np.array([0,0,1,1]);y=np.array([1,1,0,0]);T=2*np.einsum('i,j,k->ijk',y,y,y)
 T+=sum(np.einsum('i,j,k->ijk',*[d if a==b else y for a in range(3)])for b in range(3))
 T[0,0,0]-=s;T[1,1,1]-=s
 cons=LinearConstraint(sparse.vstack([G,np.ones((1,G.shape[1]))],format='csc'),
                        np.r_[T.reshape(-1),0],np.r_[T.reshape(-1),cap])
 print('start',s,cap,N,G.shape,flush=True)
 M=milp(np.ones(G.shape[1]),integrality=np.ones(G.shape[1]),bounds=Bounds(0.,2.),constraints=cons,
              options=dict(time_limit=sec,mip_rel_gap=0,disp=False))
 z=dict(sign=s,cap=cap,columns=G.shape[1],status=int(M.status),message=M.message)
 if M.x is not None:
    K=np.rint(M.x).astype(np.int64)
    assert np.max(np.abs(K-M.x))<1e-5 and (G@K==T.reshape(-1)).all()and K.sum()<=cap
    z['found']=int(K.sum())
    z['terms']=[]
    for j in np.nonzero(K)[0]:
     a,b,c=np.unravel_index(j%(N**3),(N,N,N))
     z['terms'].append((int(K[j])*(1 if j<N**3 else -1),L[a],L[b],L[c]))
 print(json.dumps(z),flush=True)
if __name__=='__main__':main()
