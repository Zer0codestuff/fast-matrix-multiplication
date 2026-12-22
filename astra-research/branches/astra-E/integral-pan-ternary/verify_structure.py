#!/usr/bin/env python3
"""Exhaustive macro-arc stencil proof, independent of Pan historical references."""
from collections import Counter
from itertools import product
Y=Counter()
records=[]
def record(F):
  arc=[t[0]for t in F]
  bits=tuple((a,b)for _,a,b,_ in F)
  sign=F[0][3]*F[1][3]*F[2][3]
  if len(set(arc))==2:
    # one arc occurs once: one of its endpoints is absent in both
    # copies of the repeated arc, so its weighted sum is zero.
    a=next(x for x in arc if arc.count(x)==1)
    b=next(x for x in arc if arc.count(x)==2)
    assert len({a,(a+1)%3}-{b,(b+1)%3})==1
    typ='weighted_marginal_zero'
  elif len(set(arc))==1:
    # Third macro index absent: its weight sum is one.
    typ='local'
  else:
    # Cyclically rename all three dummy macro summation coordinates.
    typ='forward' if arc[1]==(arc[0]+1)%3 else 'reverse'
  if typ!='weighted_marginal_zero':Y[typ,bits]+=sign
  records.append((typ,arc,bits,sign))
for h in range(2):
  # All 27 terms of unrestricted symmetric product, use simultaneous
  # cyclic rotation of the arc index to quotient its coefficient by 3.
  # Each orbit has its unique representative with first arc 0.
  for arcs in product((0,),(0,1,2),(0,1,2)):
    record([(g,h,h,1)for g in arcs])
  k=1-h
  F=[[(0,h,h,-1),(1,k,h,1),(2,h,k,1)],
     [(1,h,k,1),(2,h,h,1),(0,k,h,1)],
     [(2,k,h,-1),(0,h,k,1),(1,h,h,1)]]
  for q in product(*F):record(q)
# Symmetric all-equal macro triple must be subtracted from the orbit
# sum with -9w_i D_i^(⊗3); its dedicated signed correction cancels it.
target=Counter()
for a,b,c in product(range(2),repeat=3):
  target['forward',((a,b),(b,c),(c,a))]+=1
  target['local',((b,a),(c,b),(a,c))]+=(-1 if a!=c else 1)
F={k:v for k,v in Y.items()if v}
assert F==target,(F,target)
# Algebraic ledger for repeated-label rewrite, treating all coefficients
# as distinguished independent slots. In the weight-sum identity the
# 3 terms with exactly one S become -2w_i each (hence -6w_i total).
for w in (-1,1):
  assert (1-w)-3*2*w+9*w==1+2*w
assert 181429**250 < 76**699 and 8**699 < 336**250
import json
print(json.dumps(dict(stencil_records=len(records),forward_slots=8,local_slots=8,reverse_slots_after_cancellation=0,
                      weighted_marginal_zero=sum(t[0]=='weighted_marginal_zero'for t in records),
                      finite_base_exponent_separator='699/250',exact=True),sort_keys=True))
