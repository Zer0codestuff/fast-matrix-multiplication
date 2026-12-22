#!/usr/bin/env python3
"""Check tangent exposure for small exact multiplication seeds, over F2 and over every field when a unimodular dual is found."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import json
from prepare_and_replay import bits
from collections import Counter
# Standard 2x2 Strassen, row-major A,B and third leg C(k,i).
S=[
 ([1,0,0,1],[1,0,0,1],[1,0,0,1]),
 ([0,0,1,1],[1,0,0,0],[0,1,0,-1]),
 ([1,0,0,0],[0,1,0,-1],[0,0,1,1]),
 ([0,0,0,1],[-1,0,1,0],[1,1,0,0]),
 ([1,1,0,0],[0,0,0,1],[-1,0,1,0]),
 ([-1,0,1,0],[1,1,0,0],[0,0,0,1]),
 ([0,1,0,-1],[0,0,1,1],[1,0,0,0])]
def outer(t):
 a,b,c=t
 return [a[i]*b[j]*c[k] for i,j,k in product(range(4),repeat=3)]
assert list(map(sum,zip(*[outer(t) for t in S])))==[int(i%2==j//2 and j%2==k//2 and k%2==i//2) for i,j,k in product(range(4),repeat=3)]
def tangent(S,i):
 v=[]
 for z in range(3):
  for j in range(4):
   W=list(S[i]);W[z]=[int(k==j) for k in range(4)];v.append(outer(W))
 return v
def rank2(rows):
 H={}
 for w in rows:
  w=sum(((z&1)<<j) for j,z in enumerate(w))
  while w:
   k=w.bit_length()-1
   if k not in H:H[k]=w;break
   w^=H[k]
 return len(H)
def solve(rows,rhs):
 B={}
 for v,b in zip(rows,rhs):
  w=list(map(Fraction,v));s=Fraction(b)
  for j,(u,a) in sorted(B.items()):
   if w[j]:
    z=w[j];w=[x-z*y for x,y in zip(w,u)];s-=z*a
  if not any(w):
   if s:return None
   continue
  j=next(j for j,x in enumerate(w) if x);den=w[j]
  B[j]=([x/den for x in w],s/den)
 a=[Fraction(0)]*64
 for j,(u,v) in sorted(B.items(),reverse=True):a[j]=v-sum(u[k]*a[k] for k in range(j+1,64))
 assert all(sum(x*y for x,y in zip(a,u))==b for u,b in zip(rows,rhs))
 return a
def oriented():
 for i in range(7):
  T=outer(S[i]);V=[a for j in range(7) if j!=i for a in tangent(S,j)]
  D=[T]+V
  R=solve(D,[1]+[0]*len(V))
  Z=[[sum((a&1)<<j for j,a in enumerate(v)) for v in x] for x in S]
  W=[]
  for t in product(range(1,16),repeat=3):
   if any(not((x&y).bit_count()%2) for x,y in zip(t,Z[i])):continue
   if any(sum((x&y).bit_count()%2 for x,y in zip(t,u))>1 for j,u in enumerate(Z) if i!=j):continue
   W.append(t)
  print(i,rank2(V),rank2(D),R is not None, bool(R and all(x.denominator==1 for x in R)),len(W))
  yield {'id':i,'rank_other_tangents_F2':rank2(V),'rank_with_product_F2':rank2(D),'dual_over_Q':([str(x) for x in R] if R is not None else None),'rank1_duals_F2':W}
p=Path(__file__).resolve().parent
(p/'strassen_exposure_result.json').write_text(json.dumps(list(oriented()),indent=2)+'\n')
