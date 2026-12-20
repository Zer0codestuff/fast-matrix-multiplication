#!/usr/bin/env python3
"""Finite cyclic-algebra rigidity for the existing verified binary rank49 seed bank."""
from pathlib import Path
from itertools import product
import json
def mul2(a,b):
 c=0
 for j in range(4):
  x=a>>(4*j)&15
  c|=__import__('functools').reduce(int.__xor__,((b>>(4*k)&15) for k in range(4) if x>>k&1),0)<<(4*j)
 return c

def clos(X):
 D={};B=[]
 def add(x):
  y=x
  while x:
   i=x.bit_length()-1
   if i not in D:D[i]=x;B.append(y);return True
   x^=D[i]
  return False
 add(0x8421)
 for x in X:add(x)
 start=len(D)
 for x in B:
  for y in B:
   add(mul2(x,y));add(mul2(y,x))
  if len(D)==16:break
 return start,len(D)

P=Path(__file__).resolve().parent
F=P.parent.parent/'rank48-public/full_binary_rank49_population_flips.in'
tok=iter(map(int,F.read_text().split()));O=[]
layout=lambda i,j:1<<(4*i+j)
def tensor(a,b,c):return sum(c<<(16*(16*i+j)) for i in range(16) if a>>i&1 for j in range(16) if b>>j&1)
T=0
for i,j,k in product(range(4),repeat=3):T^=tensor(layout(i,j),layout(j,k),layout(k,i))
for j,k in enumerate(tok):
 assert k==49
 X=[tuple(next(tok) for a in range(3)) for p in range(k)];t=0
 for a,b,c in X:t^=tensor(a,b,c)
 assert t==T
 R=[clos([mul2(mul2(A[m],A[(m+1)%3]),A[(m+2)%3]) for A in X]) for m in range(3)]
 O.append((j,R))
assert len(O)==80
from collections import Counter
print('all 4096 binary coefficients verified for each bank point;',Counter(tuple(x for x in R) for j,R in O))
P.joinpath('strassen_nested_rank49_population_cyclic_rigidity_m0.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
