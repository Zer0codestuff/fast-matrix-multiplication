#!/usr/bin/env python3
"""Exhaust exact modular rank certificates for the final 56 ten-plane profiles."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from hashlib import sha256
import numpy as np
from verify_D873_DPS48_full_tangent import mod
G=np.array([int(x)for x in Path('D1048-planes.in').read_text().split()],np.int64).reshape(3,48,4,64)
Bad={}
for line in Path('D1061-macro6.out').open():
 a,k,m=map(int,line.split())
 Bad[m]=Bad.get(m,0)|1<<a
rows=[];hist=Counter()
for line in Path('D1123-ten-packet.out').open():
 s,k,m,a,*N=line.split()
 assert s=='unresolved' and k=='10' and len(N)==10
 m=int(m)
 A=tuple(i for i in range(48)if m>>i&1)
 assert len(A)==10
 Q=[]
 for a in range(3):
  C=None
  for n in range(10,1,-1):
   for H in combinations(A,n):
    if n>6:
     U=G[a,list(H)].reshape(4*n,64)
     V,r=mod(U%251,251).rref()
     if r!=4*n:continue
     Y=np.array(V.entries(),np.int64).reshape(U.shape)
     cols=[int(np.flatnonzero(z)[0])for z in Y]
     assert len(cols)==4*n
     determinant=int(mod(U[:,cols]%251,251).det());assert determinant
     C=dict(mode=a,subcohort=H,cols=cols,det_residue=determinant)
    elif not Bad.get(sum(1<<j for j in H),0)>>a&1:
     C=dict(mode=a,subcohort=H,source='D1061-direct')
    if C is not None:break
   if C is not None:break
  assert C is not None;Q.append(C)
 delta=sum(len(W['subcohort'])for W in Q)
 hist[delta]+=1
 rows.append(dict(mask=m,certificate=Q,sum=delta))
p=Path('verify-D1127-DPS48-ten-packet-exceptions.json')
s=json.dumps(dict(histogram=hist,rows=rows),separators=(',',':'))+'\n'
p.write_text(s);print(hist,'SHA',sha256(s.encode()).hexdigest())
assert len(rows)==56 and hist==Counter({25:32,21:24})
