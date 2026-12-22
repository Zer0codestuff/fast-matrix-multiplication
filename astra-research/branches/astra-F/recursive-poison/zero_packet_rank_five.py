#!/usr/bin/env python3
"""Rank5 zero-packet search in thin abstract CP coordinates; rank-four search is separate."""
from itertools import product,combinations,permutations
from pathlib import Path
import json
from zero_packet_low_dual_search import search,f2shape
from prepare_and_replay import bits
from collections import defaultdict
N=5
def sp(B):
 s=[0]
 for x in B:
  if x not in s:s+=[y^x for y in s]
 return tuple(sorted(s))
M=[];Q=[]
for d in range(3):
 H=sorted({sp(B) for B in combinations(range(1,1<<N),d) if len(sp(B))==1<<d and all(u.bit_count()!=1 for u in sp(B))})
 for W in H:
  C=[tuple(sum(1<<j for j in bits(u) if j==i) for i in range(N)) for u in W] if False else []
  V=sp(())
  for y in range(1,1<<N):
   if y in V or any((y&u).bit_count()%2 for u in W):continue
   C.append(y);V=sp(C)
  assert len(C)==N-d
  F=tuple(sum((c>>j&1)<<i for i,c in enumerate(C)) for j in range(N))
  assert min(F)>0
  Q.append((W,F))
  Cp=[tuple(sorted(sum(1<<p[j] for j in bits(x)) for x in W)) for p in permutations(range(N))]
  if W==min(Cp):M.append((W,F))
print('space orbits',len(M),'total',len(Q),flush=True)
B=None;nn=0;out=defaultdict(int)
for (U,A),(V,B0),(W,C) in product(M,Q,Q):
 d=tuple(sorted(map(len,(U,V,W))))
 if d[1]==1:continue # at least two marginals full, at most one relation
 if min(f2shape(A,B0,C))<3:continue
 out[d]+=1
 D,e,r=search(A,B0,C)
 nn+=e
 if D is not None:
  B={'relations':(U,V,W),'dual_masks':(A,B0,C),'packet':D,'marginal_ranks':f2shape(A,B0,C)}
  print('HIT',B,flush=True);break
R={'rank_cap':N,'census_before_hit':[[a,b] for a,b in out.items()],'legal_points_tested':nn,'hit':B}
(Path(__file__).parent/'zero_packet_rank_five_result.json').write_text(json.dumps(R,indent=2)+'\n')
print(R,flush=True)
