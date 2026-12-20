#!/usr/bin/env python3
"""Exhaust augmented parity check codes for q=3,k=9, coefficient rank 5, ten omitted outputs span five."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
P=Path('.')
def xor(seq):
 a=0
 for u in seq:a^=u
 return a
def bits(x):
 while x:
  q=x&-x;x^=q
  yield q.bit_length()-1
def act(a,B):return xor(B[j] for j in bits(a))
def rank(A):
 D={}
 for a in A:
  while a:
   j=a.bit_length()-1
   if j not in D:D[j]=a;break
   a^=D[j]
 return len(D)
r=8
# Fix the distinguished nonzero kernel of augmented-label -> true-quotient map.
# Adjacent swaps, one transvection and one shear generate GL3 ⋉ F2^3, of order 1344.
gens=[(2,1,4,8),(1,4,2,8),(3,2,4,8),(9,2,4,8)]
I=(1,2,4,8)
G={I};T=[I]
for u in T:
 for g in gens:
  b=tuple(act(a,g) for a in u)
  if b not in G:G.add(b);T.append(b)
assert len(G)==1344 and all(g[3]==8 for g in G)
A=set();possible=[x for x in range(1,16) if x!=r]
def good(p):
 labels=[u&7 for u in p];cnt=Counter(labels);m=len(cnt);h=Counter(cnt.values())
 if rank(labels)!=3 or rank(p)!=4:return False
 # F106/F107: m>=5, at most one triple, and no triple with a doubled neighbor.
 if m<5 or h[4] or h[3]>1 or (h[3] and h[2]):return False
 return True
for p in combinations(possible,9):
 if good(p):A.add(p)
for p in combinations(possible,8):
 for x in p:
  q=tuple(sorted((*p,x)))
  if good(q):A.add(q)
rem=set(A);O=[];cnt=Counter();hist=Counter()
while rem:
 p=min(rem);Q=[p];S={p}
 for q in Q:
  for g in gens:
   t=tuple(sorted(act(x,g) for x in q))
   assert t in A
   if t not in S:S.add(t);Q.append(t)
 assert 1344%len(S)==0
 rem.difference_update(S)
 labels=[x&7 for x in p]
 occ=tuple(sorted(Counter(labels).values(),reverse=True))
 U=[x for x in range(512) if not xor(p[j] for j in bits(x))]
 assert len(U)==32
 B=[]
 for v in sorted(U,key=lambda x:(x.bit_count(),x)):
  if rank(B+[v])>len(B):B.append(v)
 assert len(B)==5
 U2=[u for u in U if u.bit_count()==2];U3=[u for u in U if u.bit_count()==3]
 TQ=[u for u in range(512) if not xor(labels[j] for j in bits(u))]
 assert len(TQ)==64
 cnt[occ]+=len(S);hist[occ,len(U2),len(U3)]+=1
 O.append({'parity':p,'quotient':labels,'occupancy':occ,'orbit':len(S),'formal_image_basis':B,'weight2':U2,'weight3':U3})
print('augmented parity multisets',len(A),'orbits',len(O))
for k,v in sorted(cnt.items()):print(k,v)
for k,v in sorted(hist.items()):print(k,v)
(P/'strassen_nested_quota3_nine_deficient_codes.json').write_text(json.dumps({'total':len(A),'orbits':O,'by_occupancy':[(k,n) for k,n in sorted(cnt.items())]},separators=(',',':'))+'\n')
