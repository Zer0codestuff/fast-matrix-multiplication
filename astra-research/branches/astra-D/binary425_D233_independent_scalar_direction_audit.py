"""Independently audit early scalar-coset screen using binary row residuals."""
from itertools import islice
from pathlib import Path
from collections import Counter
import json
P=Path('binary425-D207-low-rank-one-color-physical-projections.log')
def row_span(L):
 K={}
 for q in L:
  while q:
   p=q.bit_length()-1
   if p not in K:K[p]=q;break
   q^=K[p]
 return [K[i] for i in sorted(K,reverse=True)]
SH=[sum(1<<u for u in range(256)if not ((u&a).bit_count()%2 or (u&b).bit_count()%2))for a in range(1,256)for b in range(a+1,256)if (a^b)>b]
assert len(SH)==10795 and len(set(SH))==10795 and all(x.bit_count()==64 for x in SH)
# For each u, a valid repair plane means every linear functional in its
# 6-dimensional annihilator is in G; in particular |G| >= 64.
Q=Counter();N=0;large=0;max_good=0
with P.open()as f:
 for l in f:
  if not l.startswith('PARTIAL '):continue
  r=int(l.split()[-1]);T=[tuple(map(int,next(f).split()))for _ in range(r)]
  if r!=30:continue
  N+=1;G={0}
  for u in range(1,256):
   rhs=sum(1<<(16+i)for i in range(4)if (u>>(2*i+1))&1)
   if not rhs:G.add(u);continue
   for x in row_span(w for a,b,w in T if (a&u).bit_count()%2):
    if (rhs>>(x.bit_length()-1))&1:rhs^=x
   if not rhs:G.add(u)
  cnt=len(G);max_good=max(max_good,cnt);Q[cnt]+=1
  if cnt<64:
   if N==2000:break
   continue
  large+=1
  ng=sum(1<<u for u in G)
  assert all(q&ng!=q for q in SH)
  if N%1000==0:print(N,dict(Q),flush=True)
  if N==2000:break
# Scope is explicitly the prefix; a separate C++ chart pass is full.
result=dict(count=N,max_good=max_good,histogram=dict(Q),large_good_sets=large)
assert N==2000
print(result,flush=True)
Path('binary425-D233-independent-scalar-direction-audit.json').write_text(json.dumps(result,indent=2)+'\n')
