#!/usr/bin/env python3
"""Independent finite tests of the exact deletion transfer criterion (not an experiment about FMM)."""
import random
from itertools import product
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import xor,bits,rank
rng=random.Random(10713);passed=0;truth=[0,0]
def choosebasis(n,d):
 R=[]
 while len(R)<d:
  t=rng.randrange(1,1<<n)
  if rank(R+[t])>len(R):R.append(t)
 return R
for _ in range(1200):
 k=rng.randrange(2,7); n=k+1+rng.randrange(4);r=rng.randrange(1,k+1)
 C=choosebasis(n,k);E=choosebasis(k,r)
 B=choosebasis(k,k)
 A=[xor(C[i] for i in bits(x)) for x in range(1<<k)]
 W=set(xor(E[i] for i in bits(u)) for u in range(1<<r))
 d=rng.randrange(1,k+1)
 D=rng.sample(B,d);S=rng.randrange(1<<n)
 def delta(x):return sum(((u&x).bit_count()%2)<<j for j,u in enumerate(D))
 native={A[w]&~S for w in W}
 direct=native<={A[u]&~S for u in range(1<<k) if delta(u)==0}
 reform={delta(w) for w in W}<={delta(u) for u in range(1<<k) if A[u]&~S==0}
 assert direct==reform
 truth[direct]+=1;passed+=1
print('independent exact GF2 finite identity checks',passed, 'cases with shortening / without',truth[1],truth[0])
