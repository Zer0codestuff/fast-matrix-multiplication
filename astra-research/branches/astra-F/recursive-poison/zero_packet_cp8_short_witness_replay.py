#!/usr/bin/env python3
"""Independent exact replay for the new sub-28 packet certificates."""
from pathlib import Path
import json
from itertools import product
P=Path(__file__).parent
records=json.loads((P/'zero_packet_smaller_cp8_full_witness.json').read_text())
def rank(V):
 B={}
 for v in V:
  while v:
   p=v&-v
   if p not in B:B[p]=v;break
   v^=B[p]
 return len(B)
best=1000;R=[]
for D in records:
 b,c,T=D['B'],D['C'],D['terms']; shape=(8,len(b),len(c))
 coords=list(product(*(range(d) for d in shape)))
 coeff=[[int(all(f>>j&1 for f,j in zip(t,u))) for u in coords] for t in T]
 columns=[sum(x<<i for i,x in enumerate(v)) for v in coeff]
 assert len(set(map(tuple,T)))==len(T)==D['found_length']<28
 count=list(map(sum,zip(*coeff)))
 assert all(n%2==0 for n in count)
 dual=[((b[j]>>i)&(c[k]>>i)&1) for i,j,k in coords]
 h=sum(n//2*a for n,a in zip(count,dual))
 assert h%2
 J=[]
 for atom in T:
  for i,d in enumerate(shape):
   u=atom.copy()
   for j in range(d):
    u[i]=1<<j
    F=[int(all(f>>k&1 for f,k in zip(u,w))) for w in coords]
    assert sum(x*y for x,y in zip(F,dual))%2==0
    J.append(sum(x<<i for i,x in enumerate(F)))
 hv=sum((v//2%2)<<i for i,v in enumerate(count))
 jr=rank(J);assert rank(J+[hv])==jr+1
 r=rank(columns)
 R.append(dict(shape=shape,ambient_coefficients=len(count),derivatives=len(J),length=len(T),wire_carry=h,
               chart=D['i'],circuit_rank=r,jacobian_rank=jr,marginal_primal_ranks=list(map(rank,zip(*T)))))
 if len(T)<best:
  best=len(T)
  (P/'zero_packet_best_sub28_verified.json').write_text(json.dumps({**D,**R[-1]},indent=2)+'\n')
print(json.dumps(R,sort_keys=True))
(P/'zero_packet_cp8_short_witness_replay_result.json').write_text(json.dumps(R,indent=2)+'\n')
