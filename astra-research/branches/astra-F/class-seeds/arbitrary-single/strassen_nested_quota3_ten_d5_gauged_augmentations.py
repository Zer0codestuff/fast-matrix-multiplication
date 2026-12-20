#!/usr/bin/env python3
"""Shared occupied-strassen-gauge rank-two cuts on the exhaustive 11-slot charts."""
from collections import defaultdict,Counter
from pathlib import Path
import json
from strassen_nested_quota4_nine_code_sat import kron,echelon,bits,reduce
F=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
A={tuple(t[:7]):set(t[8:]) for t in (list(map(int,l.split())) for l in open('strassen_nested_quota3_ten_d5_raw_rank2_m0.txt'))}
R=defaultdict(Counter)
for l in open('strassen_nested_quota3_ten_d5_gauged_rank2_fast_m0.txt'):
 tag,*t=l.split();v=list(map(int,t))
 if tag=='profile':f=tuple(v[:7]);assert f not in R
 else:
  assert tag=='gauge'
  R[f][tuple(v[7:])]+=1

# Small exact early stop once three independent within-class correction patterns are present.
def enough(seq):
 c=[]
 for x in seq:
  for y in c:x=min(x,x^y)
  if x:
   c.append(x);c.sort(reverse=True)
   if len(c)==3:return True
 return False

S=json.load(open('strassen_nested_quota3_ten_d5_augmented_rank2_m0.json'));out=[]
for i,(ff,w,n,r,old,ss) in enumerate(S):
 f=tuple(ff);assert R[f] and set().union(*R[f])==A[f]
 H=[]
 O=[kron(F[e][2],p) for e in range(7) for p in bits(f[e])]
 for x in O:
  if len(echelon(H+[x]))>len(H):H.append(x)
 B=echelon(H);T=[reduce(B,x)[1] for x in O]
 E={sum((((x&y).bit_count()%2)<<j) for j,y in enumerate(T)) for x in range(32)}
 B=echelon(E);Q={x:reduce(B,x)[0] for x in A[f]};assert len(E)==32
 L=[]
 for aug,rank,n in ss:
  U=set(aug)|{0}
  g=sum(t for r,t in R[f].items() if enough(x for x in r if Q[x] in U))
  L.append((aug,g))
 yes=sum(g!=0 for a,g in L);weights=sum(g for a,g in L)
 print(i,w,'gauge tuples',sum(R[f].values()),'distinct masks',len(R[f]),'extensions',len(ss),'survive',yes,'total viable gauge-extension',weights,flush=True)
 out.append((f,w,sum(R[f].values()),len(R[f]),L))
Path('strassen_nested_quota3_ten_d5_gauged_augmentations_m0.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
