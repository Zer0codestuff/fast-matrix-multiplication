#!/usr/bin/env python3
"""Locate genuinely deformable (or at least tangent-flexible) split-field size10 packets."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
from hashlib import sha256
from verify_D873_DPS48_full_tangent import mod
import numpy as np
# Exact reconstructed sector formulas, no heredity of ordinary ranks from F4.
exec(Path('verify_D1121_DPS48_exact_sector_pair_rigidity.py').read_text().split('Ws=[]')[0])
V=[]
for a in range(3):
 mode=[];l,r=(list(map(list,zip(*S))),list(map(list,zip(*A)))) if a<2 else (A,S)
 for h in range(48):
  X=[[mm(mm(l,[[(int(z),0)for z in row]for row in M]),r)for M in U]for U in G[a,h]]
  H=[]
  for i,j in product(range(2),repeat=2):
   D0=[[M[i][j]for M in row]for row in X]
   H.append(next(v for v in D0 if any(pn(z)for z in v)))
  mode.append(H)
 V.append(mode)
D=json.loads(Path('verify-D1128-DPS48-ten-sector-partition-final.json').read_text())
ps=[(13,4),(109,64)]
for p,w in ps:assert (w*w-w+1)%p==0
O=[]
for i,x in enumerate(D['rows']):
 K=x['K'];N=[]
 for p,w in ps:
  U=[[np.array([[v0+w*v1 for v0,v1 in V[a][j][s]]for j in K],np.int64)%p for s in range(4)]for a in range(3)]
  A=[]
  for a in range(3):
   bins=[]
   for s in range(4):
    T=U[a][s];Q,r=mod(T%p,p).rref();assert r==7
    h=[int(np.flatnonzero(row)[0])for row in np.array(Q.entries(),np.int64).reshape(T.shape)[:7]]
    bins.append(T[:,h])
   A.append(bins)
  H=[]
  for a,b,c in product(range(2),repeat=3):
   F=[A[0][2*a+b],A[1][2*b+c],A[2][2*a+c]]
   J=np.zeros((10,3,7,7,7,7),np.int64)
   for k in range(10):
    for h in range(7):
     J[k,0,h,h,:,:]=np.outer(F[1][k],F[2][k])
     J[k,1,h,:,h,:]=np.outer(F[0][k],F[2][k])
     J[k,2,h,:,:,h]=np.outer(F[0][k],F[1][k])
   z=mod(J.reshape(210,343)%p,p).rank()
   H.append(z)
  N.append(H)
 Y=[max(v)for v in zip(*N)]
 O.append(dict(K=K,prime_ranks=N,rank_lower=Y))
 print(i,K,Y,flush=True)
d=dict(results=O,max_prime_rank_histogram=dict(Counter(v for x in O for v in x['rank_lower'])))
s=json.dumps(d,separators=(',',':'))+'\n'
Path('scout-D1133-DPS48-split-tenth-packet-tangent.json').write_text(s)
print(d['max_prime_rank_histogram'],sha256(s.encode()).hexdigest())
