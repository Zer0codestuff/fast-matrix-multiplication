#!/usr/bin/env python3
from pathlib import Path
from itertools import product
import numpy as np
from verify_D873_DPS48_full_tangent import mod
import json
O=json.loads(Path('scout-D1152-DPS48-twelve-native-sector-00-jets.json').read_text())
P=O['field'];S=np.array(O['jet_coefficients'],np.int64).reshape(-1,576)
N=len(S)
def alg(x,a,b):
  Y=[(x**0)%P];Y[0][:]=0;Y[0][0]=1
  for i in range(b):Y.append(np.convolve(Y[-1],x)[:N]%P)
  T=[];L=[]
  for i,j in product(range(a+1),range(b+1)):
    T.append(np.pad(Y[j],(i,0))[:N])
    L.append((i,j))
  M,k=mod(np.array(T).T%P,P).nullspace()
  if not k:return None
  return [[(u,v,int(M[i,j]))for i,(u,v)in enumerate(L)if M[i,j]]for j in range(k)]
for h in [0,5,6,8]:
 for a in range(3):
  S0=S[:,(h*3+a)*16:(h*3+a+1)*16]
  for j in range(16):
    x=S0[:,j].copy();x[0]=0
    if sum(bool(i)for i in x)<4:continue
    for de in [(1,1),(2,1),(3,1),(2,2),(3,2),(2,3),(3,3)]:
      Q=alg(x,*de)
      if Q is not None:
         print(h,a,j,de,Q,flush=True)
         break
    else:continue
    break
