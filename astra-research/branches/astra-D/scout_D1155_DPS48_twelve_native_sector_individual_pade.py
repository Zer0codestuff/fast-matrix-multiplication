#!/usr/bin/env python3
from pathlib import Path
from itertools import product
import numpy as np
from verify_D873_DPS48_full_tangent import mod
import json
O=json.loads(Path('scout-D1152-DPS48-twelve-native-sector-00-jets.json').read_text())
P=O['field'];s=np.array(O['jet_coefficients'],np.int64).reshape(-1,576)
def rational(n,d):
    M=[];B=[]
    for j in range(n+1,len(s)):
       M.append(np.array([s[j-i]if j>=i else np.zeros(s.shape[1],np.int64)for i in range(1,d+1)]).T)
       B.append(-s[j])
    T=np.concatenate(M)
    A=np.concatenate(B)%P
    if not d:return [] if not np.any(A) else None
    F,r=mod(np.column_stack([T,A])%P,P).rref()
    i=[next(j for j in range(d+1) if F[k,j])for k in range(r)]
    if d in i:return None
    Q=np.array([0]*d)
    for k,j in enumerate(i):Q[j]=int(F[k,d])
    assert np.array_equal(T@Q%P,A)
    return Q.tolist()

Y=s.reshape(len(s),12,3,16)
for h in range(12):
 for a in range(3):
  s=Y[:,h,a,:]
  ans=None
  for t in range(10):
   for n in range(t+1):
    d=t-n;Q=rational(n,d)
    if Q is not None:ans=(n,d,Q);break
   if ans is not None:break
  print(h,a,ans)
