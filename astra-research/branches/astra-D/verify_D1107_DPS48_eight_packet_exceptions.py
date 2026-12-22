#!/usr/bin/env python3
"""Check all eight-leaf cases not already certified by D1106."""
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
 if k in (3,4,5):Bad[m]=Bad.get(m,0)|1<<a
rows=[];hist=Counter()
for line in Path('D1106-eight-packet.out').open():
 s,k,m,a=line.split()
 assert s=='unresolved' and k=='8'
 m,ma=int(m),int(a)
 A=tuple(i for i in range(48)if m>>i&1)
 assert len(A)==8 and ma.bit_count()==2
 Q=[];delta=0
 for a in range(3):
  b=0
  if ma>>a&1:
   b=6
   for H in (A,*combinations(A,7)):
    n=len(H)
    if mod(G[a,list(H)].reshape(4*n,64)%251,251).rank()==4*n:
      b=n
      Q.append((a,H))
      break
  else:
   for n in (5,4,3):
    H=next((H for H in combinations(A,n) if not Bad.get(sum(1<<j for j in H),0)>>a&1),None)
    if H is not None:
     Q.append((a,H));b=n;break
  delta+=b
 hist[delta]+=1
 rows.append(dict(mask=m,certificate=Q,sum=delta))
p=Path('verify-D1107-DPS48-eight-packet-exceptions.json')
s=json.dumps(dict(histogram=hist,rows=rows),separators=(',',':'))+'\n'
p.write_text(s);print(hist,'SHA',sha256(s.encode()).hexdigest())
