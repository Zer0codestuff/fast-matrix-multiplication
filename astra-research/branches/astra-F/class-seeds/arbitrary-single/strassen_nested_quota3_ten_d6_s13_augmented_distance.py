#!/usr/bin/env python3
"""All rank-six output geometries and exact dimension-seven distance-four trace extensions."""
from pathlib import Path
from collections import Counter
import json
from strassen_nested_quota3_nine_code_utility import bits,xor,rank
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=[t[2] for t in D[:7]]
A=[]
for s,dp in [(12,3),(13,4)]:
 src=Path(f'strassen_nested_quota3_corrected_geometry_d6_s{s}_distance_m0.txt')
 for i,l in enumerate(src.open()):
  *f,w=map(int,l.split())
  V=[xor(v<<(4*j) for j in bits(c)) for c,u in zip(F,f) for v in bits(u)]
  assert len(V)==s and rank(V)==6
  B=[];mask=0
  for r in range(1,65536):
   q=sum(((r&u).bit_count()%2)<<j for j,u in enumerate(V))
   if rank(B+[q])>len(B):B.append(q)
   if len(B)==6:break
  E={xor(v for j,v in enumerate(B) if m>>j&1) for m in range(64)}
  assert len(E)==64 and min(q.bit_count() for q in E if q)>=dp
  R=set(range(1<<s))-E;Y=[];counts=Counter()
  while R:
   q=min(R);W={q^x for x in E};R.difference_update(W)
   d=min(x.bit_count() for x in W);counts[d]+=1
   if d>=dp:Y.append(q)
  assert len(Y)==sum(n for d,n in counts.items() if d>=dp)
  A.append((s,i,f,w,B,Y,dict(sorted(counts.items()))))
 print('s',s,'geometry',sum(t[0]==s for t in A),'physical weighted',sum(t[3] for t in A if t[0]==s),'unextendable',sum(t[0]==s and not t[5] for t in A),'weighted unextendable',sum(t[3] for t in A if t[0]==s and not t[5]),'extensions',sum(len(t[5]) for t in A if t[0]==s))
Path('strassen_nested_quota3_ten_d6_distance_augmented_m0.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
