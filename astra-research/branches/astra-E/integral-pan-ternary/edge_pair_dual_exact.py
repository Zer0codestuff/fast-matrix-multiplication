#!/usr/bin/env python3
from itertools import product,permutations
from fractions import Fraction
from math import lcm
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import json
L=[A for A in product((-1,0,1),repeat=4)
   if any(A)and next(v for v in A if v)==1 and A[0]*A[2]<=0 and A[1]*A[3]<=0]
X=np.array(L,dtype=np.int8);N=len(L)
F=np.einsum('ai,bj,ck->abcijk',X,X,X).reshape(N**3,64).astype(np.int32)
J=list(product(range(4),repeat=3))
P=sorted({min(tuple(sorted(j)),tuple(sorted(k^1 for k in j)))for j in J})
A=np.zeros((64,len(P)),dtype=np.int32)
for i,j in enumerate(J):A[i,P.index(min(tuple(sorted(j)),tuple(sorted(k^1 for k in j))))]=1
H=F@A
G=np.unique(np.concatenate([H,-H],axis=0),axis=0)
for s in (1,-1):
 d=np.array([0,0,1,1]);y=np.array([1,1,0,0]);T=2*np.einsum('i,j,k->ijk',y,y,y)
 T+=sum(np.einsum('i,j,k->ijk',*[d if a==b else y for a in range(3)])for b in range(3))
 T[0,0,0]-=s;T[1,1,1]-=s
 sol=linprog(-T.reshape(-1)@A,A_ub=G,b_ub=np.ones(G.shape[0]),bounds=(None,None),method='highs')
 assert sol.success
 w=[Fraction(float(x)).limit_denominator(10**4) for x in sol.x]
 D=lcm(*(x.denominator for x in w));u=A@np.array([int(D*x)for x in w],dtype=np.int64)
 cap=max(abs(F@u))
 assert cap<=D
 low=Fraction(int(T.reshape(-1)@u),D)
 A0=[]
 for tup,y0 in zip(product(range(N),repeat=3),F@u):
  for eps in (1,-1):
   if eps*y0+5*D>=low*D:A0.append((eps,int(eps*y0),[L[i]for i in tup]))
 print(json.dumps(dict(sign=s,denominator=int(D),dual=u.tolist(),exact_atom_abs_max=int(cap),
   exact_lower=str(low),dictionary=N,all_atoms=len(F),relevant_atoms=A0)),flush=True)
