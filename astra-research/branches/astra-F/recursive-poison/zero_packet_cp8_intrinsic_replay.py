#!/usr/bin/env python3
"""Independent full coordinate replay of intrinsic chart 23."""
from pathlib import Path
import json
from itertools import product
P=Path(__file__).parent
D=next(x for x in json.loads((P/'zero_packet_cp8_restricted_min_result.json').read_text()) if x['full_chart']==23)
V=D['V'];T=D['induced_27'];S=D['shape']
assert list(map(len,V))==S==[7,4,7]
def prod(t):
 return [int(all(f>>j&1 for f,j in zip(t,u))) for u in U]
U=list(product(*(range(d) for d in S)))
def col(V,j):return sum(((x>>j)&1)<<i for i,x in enumerate(V))
h=[sum(q) for q in zip(*(prod([col(v,j) for v in V]) for j in range(8)))]
count=[sum(q) for q in zip(*(prod(t) for t in T))]
assert all(x%2==0 for x in count)
C=sum(u*(v//2) for u,v in zip(h,count))
assert C%2==1
for t0 in T:
 for j,d in enumerate(S):
  for i in range(d):
   t=t0.copy();t[j]=1<<i
   assert sum(x*y for x,y in zip(prod(t),h))%2==0
res=dict(shape=S,indices=U,products=len(T),coefficients=len(U),derivatives=len(T)*sum(S),carry=C,
         factor_banks=V,packet_factors=T,certified_scope='vanishing binary tensor; no lift preserving residues modulo 4')
print(json.dumps({k:v for k,v in res.items() if k not in ('indices','factor_banks','packet_factors')},sort_keys=True))
(P/'zero_packet_cp8_intrinsic_verified.json').write_text(json.dumps(res,indent=2)+'\n')
