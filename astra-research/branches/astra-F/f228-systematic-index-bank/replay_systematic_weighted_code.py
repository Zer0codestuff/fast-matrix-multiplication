#!/usr/bin/env python3
"""Exact expectation identity and an independent physical signed-key fixture."""
from itertools import product
from fractions import Fraction as F
import math,json
from pathlib import Path
P=Path(__file__).parent
ell,L=4,7; extra=L-ell;k=1<<ell;n=1<<L
def linear(x,cols):return sum((((x&c).bit_count()&1)<<j) for j,c in enumerate(cols))
def s(x,cols):return x|(linear(x,cols)<<ell)
def prob(cols):
 return sum((F(1,1<<(linear(x,cols).bit_count())) for x in range(1,k)),F(0))
W=[]
for cols in product(range(k),repeat=extra):
 for z in range(1,k):
  assert F(1<<z.bit_count(),1<<(s(z,cols).bit_count()))==F(1,1<<linear(z,cols).bit_count())
 W.append(prob(cols))
mean=sum(W,F(0))/len(W);assert mean==(k-1)*F(3,4)**extra
def greedy():
 cols=[]
 for i in range(extra):
  c=min(range(k),key=lambda j:prob(cols+[j]))
  cols.append(c)
  v=prob(cols)*F(3,4)**(extra-i-1)
  assert v<=mean if i==0 else v<=old
  old=v
 return cols
cols=greedy(); w=prob(cols)
assert w<=mean
C=[s(z,cols) for z in range(k)]
assert len(set(C))==k
bad={t for t in range(n) if any((t&c)==0 for c in C[1:])}
assert F(len(bad),n)<=sum(F(1,1<<c.bit_count()) for c in C[1:])<=w
# Odd characteristic fixture. Encode the integer signed index difference in F_19
# using fixed binary weights. The residue labels of genuine binary messages 0..15
# are injective. This is only a key-count test, not the trace interpolation.
q=19;K=set();uses=0
for t in range(n):
 if t in bad:continue
 H={t&c for c in C};free=set(range(n))
 while free:
  a0=min(free);free.difference_update(a0^h for h in H)
  X=[a0^(t&c) for c in C]
  for b,b1 in product(range(k),repeat=2):
   if b==b1:continue
   x,y=X[b],X[b1]^t; z=b^b1; v=x^y
   delta=(b1-b)%q
   assert v==(t^(t&C[z])) and not(v&C[z])
   for u in range(q):K.add((x,y,z,delta,u));uses+=1
upper=q*n*n*w
assert len(K)<=upper
c0=math.log2(4/3)
r=dict(L=L,ell=ell,q=q,random_generators_checked=len(W),expectation=str(mean),greedy_weight=str(w),
       relative_keys=len(K),key_upper=int(upper),uses=uses,bad_count=len(bad),limit_alpha=c0/(2+c0))
print(json.dumps(r,sort_keys=True))
(P/'replay_systematic_weighted_code_result.json').write_text(json.dumps(r,indent=2)+'\n')
