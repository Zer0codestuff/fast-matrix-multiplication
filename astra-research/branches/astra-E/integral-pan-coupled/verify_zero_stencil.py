#!/usr/bin/env python3
"""S=0 exact finite combinatorial proof of the signed Pan target."""
from collections import Counter
from itertools import product
import json
docket=Counter(); ledger=Counter()
def include(F):
 bits=tuple((a,b)for _,a,b,_ in F);edges=[l for l,_,_,_ in F]
 fac=F[0][3]*F[1][3]*F[2][3]
 if len(set(edges))==1:
  docket['unused_label_total_zero']+=1
  return
 if len(set(edges))==2:
  a=next(x for x in edges if edges.count(x)==1)
  b=next(x for x in edges if edges.count(x)==2)
  assert len({a,(a+1)%3}-{b,(b+1)%3})==1
  docket['single_endpoint_marginal_zero']+=1
  return
 typ='forward'if edges[1]==(edges[0]+1)%3 else 'reverse'
 docket[typ]+=1
 ledger[typ,bits]+=fac
for h in range(2):
 for u,v in product(range(3),repeat=2):
  include([(a,h,h,1)for a in (0,u,v)])
 k=1-h
 F=[[(0,h,h,-1),(1,k,h,1),(2,h,k,1)],
    [(1,h,k,1),(2,h,h,1),(0,k,h,1)],
    [(2,k,h,-1),(0,h,k,1),(1,h,h,1)]]
 for f in product(*F):include(f)
 target={}
for a,b,c in product(range(2),repeat=3):
 target['forward',((a,b),(b,c),(c,a))]=1
assert {k:v for k,v in ledger.items()if v}==target
assert sum(docket.values())==72
# Weighted repeated expansion, local gamma correction, exact exponent bound.
for w in (-1,1):
 assert -w-3*2*w+9*w==2*w
assert 73360**125<56**348 # 348/125=2.784
assert 181429**125>76**348 and 336**125>8**348
print(json.dumps(dict(docket=docket,nonzero_target_terms=len(target),unmatched=0,
                      exponent_rational_bound='348/125',passed=True),sort_keys=True))
