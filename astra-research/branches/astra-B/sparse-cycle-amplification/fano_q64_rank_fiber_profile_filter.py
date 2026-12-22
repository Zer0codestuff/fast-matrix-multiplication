#!/usr/bin/env python3
"""Necessary cap tests only. A surviving profile is NOT a witness."""
from functools import lru_cache
from itertools import combinations, permutations,product
from math import comb,prod
from pathlib import Path
import json
L=6;N=1<<L
lines=[I for I in combinations(range(7),3) if (I[0]+1)^(I[1]+1)^(I[2]+1)==0]
indeps=[I for I in combinations(range(7),3) if I not in lines]
paired=[(I,tuple(j for j in range(7) if j not in I)) for I in lines]
GL=[]
for a,b,c in permutations(range(1,8),3):
 p=(0,a,b,a^b,c,a^c,b^c,a^b^c)
 if len(set(p))==8:GL.append(tuple(x-1 for x in p[1:]))
assert len(GL)==168
def enum_sizes(a=(),p=1):
 if len(a)==7:
  if p*(a[-1]+1)>=N**3*a[-1]:yield a
  return
 for new in range(a[-1] if a else 4,N):
  if p*new**(7-len(a))>=N**3:break
  yield from enum_sizes(a+(new,),p*new)
def mons(d):
 return tuple((a,b,c) for a,b,c in product(range(d+1),repeat=3) if a+b+c<=d)
M=mons(L)
assert len(M)==84 and M[0]==(0,0,0)
def jet(a,k):
 x=[(a>>i)&1 for i in range(3)]
 return sum(prod(((comb(m[i],k[i])&1)*x[i]**(m[i]-k[i])) if k[i]<=m[i] else 0 for i in range(3))<<j for j,m in enumerate(M))
J={(a,k):jet(a,k) for a in range(1,8) for k in mons(L-3)}
@lru_cache(None)
def jets(rank):
 U={}
 for a,r in enumerate(rank,1):
  for k in mons(L-r-1) if r<L else ():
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
 return f!=0,len(M)-len(U)
sizes=[]
raw=set()
for v in enum_sizes():raw.update(set(permutations(v)))
while raw:
 x=raw.pop()
 orb={tuple(x[i] for i in p) for p in GL}
 raw.difference_update(orb)
 sizes.append(min(orb))
cnt=dict(caps=len(sizes),role_saturated=0,line_capacity=0,entropy=0,col_rank=0,row_rank=0,jet_plucker=0,remaining=0)
out=[]
for cap in sorted(sizes):
 if cap.count(4)>=6:cnt["role_saturated"]+=1;continue
 if any(prod(cap[i] for i in I)<N for I in lines):cnt["line_capacity"]+=1;continue
 if prod(cap)*min(cap)<N**3:cnt["entropy"]+=1;continue
 alive=[]
 for r in product(*(range(2,min(s-1,L)+1) for s in cap)):
  s=tuple(min(s,1<<r) for s,r in zip(cap,r))
  if s.count(4)>=6:continue
  if prod(s)*min(s)<N**3 or any(prod(s[i] for i in I)<N for I in lines):continue
  if any(sum(r[i] for i in H)<L for I,H in paired):continue
  cnt["col_rank"]+=1
  lb=max(L,L+comb(L,2)-sum(s-1-r for s,r in zip(s,r)))
  ub=sum(r)-max(sum(r[i] for i in I) for I in indeps)
  ub=min(ub,min(sum(r[i] for i in H)+min(r[i] for i in I)-L for I,H in paired))
  if lb>ub:continue
  cnt["row_rank"]+=1
  jr=min(tuple(r[i] for i in p) for p in GL)
  f,k=jets(jr)
  if not f or lb>L+k-1:continue
  cnt["jet_plucker"]+=1
  alive.append((r,s,lb,min(ub,L+k-1)))
 if alive:
  cnt["remaining"]+=1
  out.append(dict(cap=cap,survivors=len(alive),minimal=sum(1 for r,s,l,u in alive if l==u),examples=alive[:3]))
print(json.dumps(cnt))
(Path(__file__).parent/"FANO-Q64-RANK-FIBER-PROFILE-FILTER.json").write_text(json.dumps(dict(counts=cnt,undecided=out),indent=2)+"\n")
