#!/usr/bin/env python3
from pathlib import Path
import sys
import gzip
from collections import Counter,defaultdict
from fractions import Fraction
import json
from merge_sparse_zero import read
f=sys.argv[1]
with gzip.open(f,'rt')as z:n,U=read(z)
def dot(a,b):
 if len(a)>len(b):a,b=b,a
 P=dict(b)
 return sum(u*P.get(i,0)for i,u in a)
def rank(M):
 P={}
 for row in M:
  q=list(map(Fraction,row))
  for j,u in sorted(P.items()):
   if q[j]:
    z=q[j];q=[v-z*x for v,x in zip(q,u)]
  if any(q):
   j=next(i for i,v in enumerate(q)if v)
   P[j]=[v/q[j]for v in q]
 return len(P)
for a in range(3):
 G=defaultdict(list)
 for s,W in U:G[W[a]].append((s,W[(a+1)%3],W[(a+2)%3]))
 R=Counter()
 sav=0
 for key,V in G.items():
  n0=len(V)
  if n0<2:continue
  S=[p for p,x,y in V];A=[[dot(x,Y)for q,Y,Z in V]for p,x,y in V]
  B=[[dot(y,Z)for q,Y,Z in V]for p,x,y in V]
  M=[[sum(A[i][k]*S[k]*B[k][j]for k in range(n0))for j in range(n0)]for i in range(n0)]
  L=rank(M)
  if L<n0:
    W=Counter()
    for q,Y,Z in V:
     for i,v in Y:
      for j,w in Z:W[i,j]+=q*v*w
    height=max(map(abs,W.values()),default=0)
  else:height=n0
  R[n0,L,height]+=1;sav+=n0-max(L,height)
 print(json.dumps(dict(n=n,source=f,leg=a,distribution={str(k):x for k,x in R.items()},sum_local_rank_deficits=sav)))
