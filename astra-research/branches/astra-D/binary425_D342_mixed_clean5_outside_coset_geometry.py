"""Relaxed rank-four outside-coset geometry, normalizing the shared mixed rays."""
from itertools import product,combinations
from collections import Counter
import json
from pathlib import Path
def pm(a,b):return sum(b<<(3*i)for i in range(3)if a>>i&1)
def basis(V):
 R={}
 for v in V:
  while v:
   p=v.bit_length()-1
   if p not in R:R[p]=v;break
   v^=R[p]
 return tuple(R.values())
def shape(b0):
 W=set()
 # All allowed shapes are singleton, a full pair on one factor line,
 # or three corners of a 2x2 rectangle.
 for a,b in product(range(1,8),repeat=2):
  S=sorted(set(product({1,a},{b0,b})))
  for k in (1,2,3):
   for Q in combinations(S,k):
    if (1,b0) not in Q:continue
    if k==2 and Q[0][0]!=Q[1][0] and Q[0][1]!=Q[1][1]:continue
    if k==3 and len(S)!=4:continue
    W.add(Q)
 return sorted(W)
def isspan(B,x):
 q=basis((*B,x));return len(q)==len(B)
cnt=Counter();examples={}
for A,B in product(shape(1),shape(2)):
 if not any(a!=u and b==v for (a,b),(u,v)in product(A,B)):continue
 M0=basis(pm(a,b)^pm(1,1)for a,b in A);M1=basis(pm(u,v)^pm(1,2)for u,v in B)
 K=basis((*M0,*M1))
 if len(K)!=len(M0)+len(M1):continue
 T=pm(1,3)
 if isspan(K,T):continue
 H=basis((*K,T));tag=(len(A),len(B))
 cnt[tag+(0,)]+=1;L=[]
 for (a,b),(u,v)in product(A,B):
  if a==u or b==v:continue
  C=pm(a^u,b^v);Z=pm(a,v)^pm(1,2)
  if isspan(K,C) or isspan(basis((*H,C)),Z):continue
  L.append((a,b,u,v))
 if not L:continue
 cnt[tag+(len(L),)]+=1
 examples.setdefault(tag,[]).append(dict(left=A,right=B,edges=L))
print('normalization covers all ≤3D factor supports because each axis sees two 2-ray sets sharing one ray')
print('counts (size0,size1,num correcting high survivors), with 0 row all candidate coset pairs')
print(sorted(cnt.items()))
d={str(k):v for k,v in sorted(examples.items())}
print('examples',[(k,v[0])for k,v in d.items()])
Path('binary425-D342-mixed-clean5-outside-coset-geometry.json').write_text(json.dumps(d,indent=2)+'\n')
