#!/usr/bin/env python3
from itertools import product
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import json
L=[A for A in product((-1,0,1),repeat=4)
   if any(A)and next(v for v in A if v)==1 and A[0]*A[2]<=0 and A[1]*A[3]<=0]
X=np.array(L,dtype=np.int8);N=len(L)
F=np.einsum('ai,bj,ck->abcijk',X,X,X).reshape(N**3,64)
G=sparse.csr_array(np.concatenate([F,-F],axis=0),dtype=np.float64)
for s in (1,-1):
 d=np.array([0,0,1,1]);y=np.array([1,1,0,0]);T=2*np.einsum('i,j,k->ijk',y,y,y)
 T+=sum(np.einsum('i,j,k->ijk',*[d if a==b else y for a in range(3)])for b in range(3))
 T[0,0,0]-=s;T[1,1,1]-=s
 sol=linprog(-T.reshape(-1),A_ub=G,b_ub=np.ones(G.shape[0]),bounds=(None,None),method='highs')
 assert sol.success
 D=10**6;u=np.array([round(D*x)for x in sol.x],dtype=np.int64)
 cap=max(abs(F@u));low=Fraction(int(T.reshape(-1)@u),int(max(cap,D)))
 print(json.dumps(dict(sign=s,denominator=int(max(cap,D)),dual=u.tolist(),exact_atom_abs_max=int(cap),
                       exact_lower=str(low),dictionary=len(L),all_atoms=len(F))),flush=True)
