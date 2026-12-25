#!/usr/bin/env python3
from itertools import product
from math import gcd,lcm
from fractions import Fraction
import json
cases=primechecks=seqchecks=0
for D in (3,5,7,9,15,21,25,27,45,63,75,105,225):
 ps=[p for p in (3,5,7) if D%p==0]
 for x in product(range(-4,5),repeat=3):
  if gcd(D,gcd(gcd(x[0],x[1]),x[2]))!=1:continue
  # Enumerate literal all binary projections and valuations captured.
  den=[Fraction(sum(a*b for a,b in zip(u,x)),D).denominator for u in product((0,1),repeat=3)]
  assert lcm(*den)==D
  for p in ps:
   q=p
   while D%(q*p)==0:q*=p
   assert sum(d%q!=0 for d in den)<=len(den)//2;primechecks+=1
  for a in den:
   for b in den:
    d=lcm(a,b);assert D%d==0;seqchecks+=1
  cases+=1
print(json.dumps(dict(primitive_vectors=cases,full_prime_power_probability_checks=primechecks,cumulative_lcm_checks=seqchecks),sort_keys=True,separators=(',',':')))
