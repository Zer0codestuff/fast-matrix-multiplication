#!/usr/bin/env python3
"""Check exact macro-triple flattening and pair-rank to triage local merges."""
from itertools import permutations, product, combinations
from fractions import Fraction as Q
import json
A=list(permutations(range(3),2));ix={(p,q,i,j):k for k,(p,q,(i,j))in enumerate(product(range(2),range(2),A))}
def b(T):
 a=[0]*24
 for (i,u) in T:a[i]=u
 return a
T=[]
for h in range(2):
 for i,j,k in ((0,1,2),(0,2,1)):
  v=b((ix[h,h,p,q],1)for p,q in ((i,j),(j,k),(k,i)))
  T.append([v,v,v])
for h in range(2):
 q=1-h
 for i,j,k in permutations(range(3)):
  T.append([b(((ix[h,h,i,j],-1),(ix[q,h,j,k],1),(ix[h,q,k,i],1))),
            b(((ix[h,q,j,k],1),(ix[h,h,k,i],1),(ix[q,h,i,j],1))),
            b(((ix[q,h,k,i],-1),(ix[h,q,i,j],1),(ix[h,h,j,k],1)))])
def rk(M):
 R={}
 for v in M:
  v=list(map(Q,v))
  for j,u in sorted(R.items()):
   if v[j]:
    c=v[j];v=[x-c*y for x,y in zip(v,u)]
  if any(v):
   i=next(i for i,x in enumerate(v)if x);a=v[i];R[i]=[x/a for x in v]
 return len(R)
def dy(A,B):return [a*b for a in A for b in B]
F=[rk(v[a]for v in T)for a in range(3)]
P=[rk(dy(v[a],v[b])for v in T)for a,b in combinations(range(3),2)]
print(json.dumps(dict(triple_total=len(T),individual_legs=F,pair_columns=P,pair_check_exact=True)))
