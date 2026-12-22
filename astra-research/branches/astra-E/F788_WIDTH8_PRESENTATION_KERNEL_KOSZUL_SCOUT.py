#!/usr/bin/env python3
"""A-kernel from relative evaluation Q⊗Hom(Q,H)→H; Koszul obstruction scout."""
from F784_WIDTH8_AUGMENTED_PAIR_KOSZUL_BUILD import *
from itertools import combinations
from functools import lru_cache

def nul(C,p):
 piv={};out=[]
 for j,c in enumerate(C):
  u={i:a%p for i,a in c.items() if a%p};v={j:1}
  while u:
   i=min(u);a=u[i]
   if i not in piv:
    ai=pow(a,-1,p)
    piv[i]=({i:b*ai%p for i,b in u.items()},{i:b*ai%p for i,b in v.items()})
    break
   nu,nv=piv[i]
   for A,B in ((u,nu),(v,nv)):
    for i,b in B.items():
     z=(A.get(i,0)-a*b)%p
     if z:A[i]=z
     else:A.pop(i,None)
  else:out.append(v)
 return out

@lru_cache(None)
def kernel(x,p):
 X=ctx['basis']([x]);C=[]
 for i,term in enumerate(X):
  for j in range(4):
   col={}
   for a,b in term:
    if a==j:continue
    y,z,s=ctx['wedge'](j,a)
    key=b,y,z
    col[key]=col.get(key,0)+s
   C.append(col)
 K=nul(C,p)
 return 2+ctx['cost'](x),K

def flat(T,P,d,k,mode,p):
 nz=[]
 m=len(T);n=max(j//4 for c in T for j in c)+1
 for b in range(m if mode==0 else n):
  for z in combinations(range(d),k):
   c={}
   for t,v in enumerate(T):
    if mode==0 and t!=b:continue
    for j,f in v.items():
     h,a=divmod(j,4)
     if mode==1 and h!=b:continue
     for i,w in enumerate(P[a]):
      if i in z or w==0:continue
      sign=(-1)**sum(u<i for u in z)
      key=((h if mode==0 else t),tuple(sorted((*z,i))))
      c[key]=c.get(key,0)+f*w*sign
   nz.append(c)
 return ctx['rank'](nz,p)
@lru_cache(None)
def rankslot(x,P,d,k,mode,p):
 m,K=kernel(x,p)
 return flat(K,P,d,k,mode,p) if K else 0
if __name__=='__main__':
 p=int(sys.argv[1]);out=pars(p)
 pp=[tuple(tuple(int(i==j)for j in range(4))for i in range(4))]
 pp.extend(((1,0,0),(0,1,0),(0,0,1),v)for v in ((0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,0,1),(1,1,1),(1,2,3)))
 from math import comb
 for i,X in enumerate(out):
  K=sum(len(kernel(x,p)[1])for x in X)
  best=(-10000,)
  for P in pp:
   d=len(P[0])
   for k in range(1,d-1):
    for mode in (0,1):
     r=sum(rankslot(x,P,d,k,mode,p) for x in X)
     loss=(K-24)*comb(d,k if mode==0 else k+1)
     v=(r-loss-24*comb(d-1,k),r,loss,d,k,mode,P)
     if v>best:best=v
  print(i,K,best)
