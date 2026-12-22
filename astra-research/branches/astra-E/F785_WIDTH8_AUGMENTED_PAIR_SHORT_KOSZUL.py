#!/usr/bin/env python3
"""Complement to F784: exterior powers of the small factor, optionally projected."""
import importlib.util
from itertools import combinations
from functools import lru_cache
import sys
spec=importlib.util.spec_from_file_location('f784','F784_WIDTH8_AUGMENTED_PAIR_KOSZUL_BUILD.py')
f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
def local_rank(A,dim,p,k,s=0):
 z=[]
 for j in range(max((b if s else c) for a,b,c in A)+1):
  for pre in combinations(range(dim),k):
   d={}
   for a,b,c in A:
    if s==0:b,c=c,b
    if b!=j:continue
    for i,x in enumerate(a):
     if i in pre or x==0:continue
     fct=(-1)**sum(num<i for num in pre)
     idx=(tuple(sorted((*pre,i))),c)
     d[idx]=d.get(idx,0)+x*fct
   z.append(d)
 if p:
  return f.ctx['rank'](z,p)
 from fractions import Fraction as F
 piv={}
 for c in z:
  c={i:F(x) for i,x in c.items() if x}
  while c:
   i=min(c);a=c[i]
   if i not in piv:
    piv[i]={j:b/a for j,b in c.items()};break
   for j,b in piv[i].items():
    c[j]=c.get(j,0)-a*b
    if not c[j]:del c[j]
 return len(piv)
@lru_cache(None)
def get(l,r,proj,dim,p,k,s):
 m=2+f.ctx['cost'](l);n=2+f.ctx['cost'](r)
 assert min(m,n)==2
 A=[]
 if m>=n:
  for j,term in enumerate(f.ctx['basis']([l])):
   for a,c in term:
    A.append((proj[2*(a%2)+a//2],j,c))
 else:
  for j,term in enumerate(f.ctx['basis']([r])):
   for a,b in term:
    A.append((proj[a],b,j))
 return local_rank(A,dim,p,k,s)
if __name__=='__main__':
 p=int(sys.argv[1]);pars=f.pars(p or 101)
 for dim,projs in ((4,[tuple(tuple(int(i==j) for j in range(4)) for i in range(4))]),(3,[((1,0,0),(0,1,0),(0,0,1),v) for v in ((0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,0,1),(1,1,1),(1,2,3))])):
  for proj in projs:
   for s in (0,1):
    for k in range(1,dim-1):
     v=[(sum(get(l,r,proj,dim,p,k,s) for l,r in zip(L,R[::-1])),i,j) for i,L in enumerate(pars) for j,R in enumerate(pars)]
     print(p,dim,proj,k,s,max(v),min(v))
