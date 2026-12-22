#!/usr/bin/env python3
"""Centroid dimension and native-faithfulness kernel dimensions in augmented pair tensor."""
from F784_WIDTH8_AUGMENTED_PAIR_KOSZUL_BUILD import *
from functools import lru_cache

def block(x,y):
 m=2+ctx['cost'](x);n=2+ctx['cost'](y)
 assert min(m,n)==2
 A=[]
 if m>=n:
  for j,term in enumerate(ctx['basis']([x])):
   for a,c in term:
    A.append((2*(a%2)+a//2,j,c))
 else:
  for j,term in enumerate(ctx['basis']([y])):
   for a,b in term:
    A.append((a,b,j))
 return m,n,A
@lru_cache(None)
def one(x,y,xp,yp,p):
 m,n,T=block(x,y);M,N,S=block(xp,yp)
 C=[]
 # X: k^m -> k^M. Y:k^n->k^N. Solve S_a X - Y T_a=0.
 for u,v in product(range(M),range(m)):
  C.append({(a,c,v):1 for a,b,c in S if b==u})
 for u,v in product(range(N),range(n)):
  C.append({(a,u,b):-1 for a,b,c in T if c==v})
 r=len(C)-ctx['rank'](C,p)
 return r
if __name__=='__main__':
 p=int(sys.argv[1]);out=pars(p)
 vals=[]
 for i,P in enumerate(out):
  for j,Q in enumerate(out):
   Z=list(zip(P,Q[::-1]))
   m=[[one(*x,*y,p) for x in Z]for y in Z]
   vals.append((sum(map(sum,m)),i,j,m))
 for x in sorted(vals)[:3]:print(x)
 print(len(vals),min(a for a,*_ in vals),sum(a<24 for a,*_ in vals))
