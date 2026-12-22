#!/usr/bin/env python3
from itertools import combinations,combinations_with_replacement,permutations,product
from collections import Counter
from math import comb,prod
import json
from pathlib import Path
rt=Path(__file__).parent
GL=[]
for a,b,c in permutations(range(1,8),3):
 p=(0,a,b,a^b,c,a^c,b^c,a^b^c)
 if len(set(p))==8:GL.append(p)
P=set()
lines=[q for q in combinations(range(1,8),3) if q[0]^q[1]^q[2]==0]
indeps=[q for q in combinations(range(1,8),3) if q[0]^q[1]^q[2]]
for s in combinations_with_replacement(range(4,33),7):
 if prod(s)>=32**3:continue
 for p in set(permutations(s)):
  t=(0,)+p
  if any(tuple(t[i] for i in g)<t for g in GL):continue
  if any(prod(t[i] for i in Q)<32 for Q in lines):continue
  u=min((tuple(t[i] for i in g) for g in GL),key=lambda a:(a[1]*a[2]*a[4],a[1],a[2],a[4],a))
  P.add(u[1:])
assert len(P)==8
def monomials(d):
 return tuple((a,b,c) for a,b,c in product(range(d+1),repeat=3) if a+b+c<=d)
mons=monomials(5)
assert len(mons)==56 and mons[0]==(0,0,0)
def jet(a,k):
 x=[(a>>i)&1 for i in range(3)]
 mask=0
 for j,m in enumerate(mons):
  v=1
  for i in range(3):
   if k[i]>m[i]:v=0;break
   v&=(comb(m[i],k[i])&1)*x[i]**(m[i]-k[i])
  mask|=v<<j
 return mask
J={(a,k):jet(a,k) for a in range(1,8) for k in monomials(3)}
def jetspace(rank):
 U={}
 for a,r in enumerate(rank,1):
  for k in monomials(4-r) if r<5 else ():
   m=J[a,k]
   while m:
    j=(m&-m).bit_length()-1
    if j in U:m^=U[j]
    else:U[j]=m;break
 f=1
 while f:
   j=(f&-f).bit_length()-1
   if j not in U:break
   f^=U[j]
 return (f!=0),56-len(U)
caps=[(tuple(i for i in range(1,8) if i not in line),line) for line in lines]
def codim_bound(line_size):
 # An entire physical t-fiber has to be represented by the three
 # role labels in that SAME quotient fiber.
 w=prod(line_size)
 if w<32:return -1
 c=0
 while (32 << (2*(c+1)))<=w:c+=1
 return c
out=[]
for cap in sorted(P):
 # Algebra closure is applied to actual support sizes, which are
 # between four and these cap sizes by the independent min2/min3 bound.
 rs=[]
 for size in product(*(range(4,c+1) for c in cap)):
  Wmax=sum(x-1 for x in size)-15
  alive=[];before=0
  for rank in product(*(range((c-1).bit_length(),min(5,c-1)+1) for c in size)):
   if any(sum(rank[i-1] for i in I)>Wmax for I in indeps):continue
   before+=1
   feasible,dim=jetspace(rank)
   if not feasible: continue
   delta=sum(c-1-r for c,r in zip(size,rank))
   Wlower=max(5,15-delta)
   if 5+dim-1<Wlower:continue
   if any(sum(rank[a-1] for a in H)+min(rank[a-1] for a in I)+codim_bound(size[a-1] for a in I)-5<Wlower for H,I in caps):continue
   alive.append((rank,dim,delta))
  rs.append(dict(sizes=size,before=before,after=len(alive),ranks=alive))
 out.append(dict(cap=cap,sizes=rs))
 print(cap, sum(x['before'] for x in rs),sum(x['after'] for x in rs),
       [(x['sizes'],x['after']) for x in rs if x['after']])
(rt/"FANO-Q32-PAIRED-CAP-QUOTIENT-FILTER.json").write_text(json.dumps(out,indent=2)+"\n")

assert all(not s["after"] for p in out for s in p["sizes"])
