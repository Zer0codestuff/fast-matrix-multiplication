#!/usr/bin/env python3
"""Independent cross-only graph audit; score DP over union neighborhoods, not atom subsets."""
import json,sys
from pathlib import Path
from itertools import product
from fractions import Fraction
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from strassen_nested_robust_cyclic_algebra_utility import stable_subsets,val
E={n:r for n,*_,r in json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json'))}
M={n:r for n,*_,r in json.load(open(P/'strassen_nested_middle_leg_open_contractions_m0.json'))}
B={n:I for n,I,S in json.load(open(P/'strassen_nested_robust_cyclic_algebra_m0.json'))}
R=[]
for n,T in catalog():
 if n not in B:continue
 I=B[n];W=sum(1<<j for j in I);H=[j for j in range(48) if not(W>>j&1)];U=[[sum(1<<j for j in s) for u,s in stable_subsets(T,I,m)] for m in range(3)]
 def union_max(E0):
  N={z:0 for z in H};J={z:0 for z in H};locks=0
  for i,j in E0:
   if i in I:i,j=j,i
   assert i in N
   if j in N:
    if i==j:locks|=1<<i
    else:J[i]|=1<<j;J[j]|=1<<i
   else:N[i]|=1<<j
  V=[(0,0)]
  for z in H:
   if not(locks>>z&1):V.extend((u|(1<<z),m|N[z]) for u,m in V[:] if not (u&J[z]))
  D={}
  for k,m in V:D[m]=max(D.get(m,0),k.bit_count())
  return D
 Q=[set(x&y for x,y in product(U[a],U[b])) for a,b in [(0,1),(1,2),(0,2)]]
 for b0 in (0,1,2):
  def keep(i,j,v):
   x,y=2 if i in I else b0,2 if j in I else b0
   v=val(Fraction(v));return v<min(x+(0 if j in I else -2),y+(0 if i in I else -2),x+y)
  S=[(i,j) for i,j,v,*r in E[n] if keep(i,j,v)]
  Z=[(i,j) for i,j,*v in M[n] if keep(i,j,v[-1])]
  D=[union_max(S),union_max(S),union_max(S+Z)]
  caps={}
  for d,q0 in zip(D,Q):
   for m,k in d.items():
    for q in q0:
     Z0=m&q; b=20-k-q.bit_count()+Z0.bit_count()
     assert b>=0
     if b<Z0.bit_count():caps[Z0]=min(caps.get(Z0,32),b)
  F=0
  for z,b in caps.items():
   if b==0:F|=z
  cap={}
  for z,b in caps.items():
   z&=~F
   if b<z.bit_count():cap[z]=min(cap.get(z,32),b)
  print(n+':'+str(b0),W,F,len(cap),*(u for m,b in sorted(cap.items(),key=lambda z:(z[1],-z[0].bit_count())) for u in (m,b)),flush=True)
