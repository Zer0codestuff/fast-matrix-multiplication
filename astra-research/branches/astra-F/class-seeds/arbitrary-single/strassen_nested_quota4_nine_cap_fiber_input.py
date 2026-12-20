#!/usr/bin/env python3
'''
Generate all eligible occupied gauge triples for F125 geometry. An actual duplicate pair has
zero augmented residual, hence its literal gauge bitmasks in the already exhaustive raw atlas
cover its actual occupied gauge tuple. We do not restrict unoccupied leaves at this stage.
'''
import json
from collections import defaultdict
from itertools import product
from pathlib import Path
P=Path(__file__).resolve().parent

def bits(x):
 while x:
  least=x&-x
  yield least.bit_length()-1
  x^=least

caps={int(i) for i in json.loads((P/'strassen_nested_quota4_nine_cap_only_rectangular_m0.json').read_text())}
G=json.loads((P/'strassen_nested_quota3_nine_d5_geometry_m0.json').read_text())['orbits']
info={tuple(G[i][0]):(i,G[i][1]) for i in caps}
weights={i:w for i,w in info.values()}
E={i:tuple(j for j,v in enumerate(f) if v) for f,(i,w) in info.items()}
F={i:f for f,(i,w) in info.items()}
I={}
for l in (P/'strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt').open():
 t=list(map(int,l.split()))
 if tuple(t[:7]) not in info: continue
 assert t[12].bit_count()==1 and t[12]!=1
 I[info[tuple(t[:7])][0]]=t[12].bit_length()-1
assert I.keys()==caps
S=defaultdict(set)
ANK=defaultdict(set)
seen=set()
for l in (P/'strassen_nested_quota3_nine_d5_raw_pair_options_m0.txt').open():
 tag,_,raw=l.partition(' ')
 if tag=='profile':
  f=tuple(map(int,raw.split()[:7]));i=info.get(f,(None,))[0]
  if i is not None:assert i not in seen;seen.add(i)
 elif i is not None:
  assert tag=='pair'
  v=list(map(int,raw.split()))
  if v[5]==0:
   assert len(v)==13
   ANK[i].add(tuple(v[:5]+v[6:]))
   S[i].update(product(*(list(bits(v[6+j])) for j in E[i])))
assert seen==S.keys()==caps
assert sum(len(v) for v in S.values())==2160
import sys
if sys.argv[1:]==['--anchors']:
 assert sum(len(a) for a in ANK.values())==303
 for i in sorted(ANK):
  for u in sorted(ANK[i]):print(i,*u)
else:
 assert not sys.argv[1:]
 for i in sorted(S):
  for u in sorted(S[i]):print(i,weights[i],*E[i],*F[i],I[i],*u)
