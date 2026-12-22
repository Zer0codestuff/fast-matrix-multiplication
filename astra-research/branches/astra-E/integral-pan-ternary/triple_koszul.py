#!/usr/bin/env python3
from triple_scan import T
from itertools import combinations, permutations
from collections import defaultdict
import json
p=101
def reduce(V,n,p):
 R={}
 for v in V:
  v={j:c%p for j,c in v.items()if c%p}
  while v:
   j=min(v);z=v[j]
   if j not in R:
    a=pow(z,-1,p)
    R[j]={k:a*c%p for k,c in v.items()};break
   for k,c in R[j].items():
    x=(v.get(k,0)-z*c)%p
    if x:v[k]=x
    else:v.pop(k,None)
 return sorted(R)
def compute(P,p,j):
 d=14;A=list(combinations(range(d),j));B={a:i for i,a in enumerate(combinations(range(d),j+1))}
 V=[{} for _ in range(len(A)*d)]
 for u,v,w in P:
  for i,I in enumerate(A):
   X=[(B[tuple(sorted((*I,k)))]*d,((-1)**sum(t<k for t in I))*u[k])
      for k in range(d)if k not in I and u[k]]
   for a in range(d):
    if not v[a]:continue
    M=V[i*d+a]
    for k,s in X:
     for b,u0 in enumerate(w):
      if u0:M[k+b]=M.get(k+b,0)+s*v[a]*u0
 return len(reduce(V,len(B)*d,p))
def main():
 j=int(__import__('sys').argv[1])
 J=[reduce([dict(enumerate(t[a]))for t in T],24,p)for a in range(3)]
 assert all(len(x)==14 for x in J)
 Q=[[ [t[a][k]for k in J[a]]for a in range(3)]for t in T]
 for mode in permutations(range(3)):
  z=[[t[a]for a in mode]for t in Q]
  r=compute(z,p,j)
  print(json.dumps(dict(j=j,mode=mode,rank=r,prime=p,rank_per_simple=__import__('math').comb(13,j))),flush=True)
if __name__=='__main__':main()
