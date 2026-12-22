#!/usr/bin/env python3
"""Exact standard Strassen rank-one anchor graph in cyclic physical coordinates."""
from pathlib import Path
from ast import parse,literal_eval,Assign,Call
import numpy as np
from itertools import product,combinations
from fractions import Fraction as Q
import json
from hashlib import sha256
src=Path('verify_D1046_DPS48_all_ring_336_eisenstein.py')
Z=parse(src.read_text())
K={}
for fn in Z.body:
 if getattr(fn,'name',None)=='main':
    for v in fn.body:
       if isinstance(v,Assign)and getattr(v.targets[0],'id',None)in ('A','B','C'):
          K[v.targets[0].id]=literal_eval(v.value.args[0])
X=[np.array(K[k],dtype=object).reshape(7,2,2)for k in 'ABC'];X[2]=X[2].transpose(0,2,1)
E=[]
for h in range(1,7):
   Y=[]
   for a in range(3):
      B=X[a][h];c=next(j for j in range(2)if any(B[:,j]));l=B[:,c];i=next(i for i in range(2)if l[i]);r=np.array([Q(x,l[i])for x in B[i]],object)
      assert np.array_equal(np.outer(l,r),B);Y.append((l,r))
   E.append(Y)
O=[]
for a in range(3):
   L=[x[a][0]for x in E];R=[x[(a-1)%3][1]for x in E]
   D=np.array(R,object)@np.array(L,object).T
   assert all(D[i,i] for i in range(6))
   N=[{i}|{j for j in range(6)if D[i,j]}for i in range(6)]
   for h,i in product(range(6),repeat=2):
      if h in N[i]:N[i]|=N[h]
   assert all(len(q)==6 for q in N)
   def g(M):
     J=next(j for j in combinations(range(6),2)if M[j[0]][0]*M[j[1]][1]!=M[j[0]][1]*M[j[1]][0])
     return [list(J),str(M[J[0]][0]*M[J[1]][1]-M[J[0]][1]*M[J[1]][0])]
   O.append(dict(a=a,L=[[str(x)for x in r]for r in L],R=[[str(x)for x in r]for r in R],
       contraction=[[str(x)for x in r]for r in D],L_basis=g(L),R_basis=g(R)))
assert all(np.array_equal(Y[0],np.eye(2,dtype=object))for Y in X)
p=Path('verify-D1218-DPS48-noncentral-anchor-inner-certificate.json');s=json.dumps(O,indent=2)+'\n';p.write_text(s);print(sha256(s.encode()).hexdigest())
