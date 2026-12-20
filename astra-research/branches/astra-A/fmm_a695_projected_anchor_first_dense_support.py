"""Enumerate every minimum-size density violation in the double-native quotient over F2."""
from itertools import combinations
from collections import defaultdict,Counter
import json
F=json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))
def mask(L):return sum(1<<j for j in L)
def canonical_span(u,v):return tuple(sorted((u,v,u^v)))
def canonical_three(u,v,w):return tuple(sorted((u,v,u^v,w,u^w,v^w,u^v^w)))
out=[]
for case in F:
 B=case['block'];a=case['free_axis'];U=[(i,mask(u),mask(v))for i,u,v in case['reduced_anchor_pair_factors']]
 seen=set();R=[]
 for role in [0,1]:
  P=defaultdict(list)
  for i,*V in U:P[V[role]].append((i,V[1-role]))
  L=list(P)
  # If only one anchor per line, a plane cannot contain six.
  Z=set(canonical_span(u,v)for u,v in combinations(L,2)if len(P[u])+len(P[v])+len(P.get(u^v,()))>=6)
  print(B,a,role,'first space planes',len(Z),'largest group',max(map(len,P.values())),flush=True)
  for z in sorted(Z):
   S=defaultdict(list)
   for u in z:
    for i,v in P.get(u,()):S[v].append(i)
   seenQ=set()
   for u,v,w in combinations(S,3):
    if u^v==w:continue
    q=canonical_three(u,v,w)
    if q in seenQ:continue
    seenQ.add(q)
    K=sorted(i for x in q for i in S.get(x,()))
    assert len(K)<=6 # injective projected anchor dyads.
    if len(K)==6:
     assert tuple(K)not in seen
     seen.add(tuple(K))
     R.append(dict(role=role,ids=K,plane=[str(u)for u in z],space=[str(v)for v in q]))
 print(B,a,'dense overload six',len(R),Counter(x['role']for x in R),flush=True)
 out.append(dict(block=B,free_axis=a,dense_six=R))
with open('FMM-A695-projected-anchor-first-dense-support.json','x')as f:json.dump(out,f,separators=(',',':'));f.write('\n')
