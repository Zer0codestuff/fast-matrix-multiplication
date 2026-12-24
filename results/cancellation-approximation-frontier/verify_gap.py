#!/usr/bin/env python3
from fractions import Fraction as F
import random,json
gap_count=0;group_count=0
rng=random.Random(38491)
for g in [F(1,2),F(1,3),F(1,10),F(1,100),F(1,2**20),F(99,100)]:
 delta=g**4/2**80;a=g*delta/512
 assert delta <= g/64
 assert (1-g/16+g/32)**2 <= 1-g/32
 assert (1-g/32)/(1-delta) <= 1-g/64
 theta=1-3*g/4
 assert theta <= (1-g/2)*(1-g/32)
 assert F(1,256)*g+4/delta*a <= g/32
 assert (1-g/2)/(1-g/8) <= 1-3*g/8
 assert 1-(1-g+g/100)/theta >= g/5
 # synthetically generated light-cover partitions with arbitrary cap:
 # verify ≤ceil(n/cap) batches per side, no missing/duplicate indices.
 for n,cap in [(32,1),(32,3),(64,4),(97,7),(131,9)]:
  E=[divmod(t,n) for t in rng.sample(range(n*n),n*n//2)]
  A=[];B=[]
  for i,j in E:
   (A if (i+j)%3 else B).append((i,j))
  out=[]
  for side,flip in [(A,False),(B,True)]:
   buckets={}
   for t in side:
    key=t[int(flip)]
    buckets.setdefault(key,[]).append(t)
   groups=[[] for _ in range((n+cap-1)//cap)]
   for li in buckets.values():
    for k,t in enumerate(li):groups[k//cap].append(t)
   for grp in groups:
    counts={}
    for t in grp:
     key=t[int(flip)]
     counts[key]=counts.get(key,0)+1
    assert max(counts.values(),default=0)<=cap
    out.extend(grp)
   group_count+=len(groups)
  assert sorted(out)==sorted(E)
 gap_count+=1
# Exact scalar bound used for entropy comparison: g² log(1/g)≤1,
# elementary calculus, and 2^-80*(120+9)<1/65536.
assert F(129,2**80)<F(1,65536)
print(json.dumps({"gap_fixtures":gap_count,"group_partitions":group_count,"exact_rational_guards":"PASS"},sort_keys=True))
