#!/usr/bin/env python3
"""Rank census in explicit small-resolution normal chart at a punctual center.
Y: (a,s,u,v), base (A,x,y,z)=(a-us,u,us+v,-vs), punctual pullback monomial ideal I(a,s).
Sections of O(d) along s represented by u^k v^(n-k) s^j (0<=j<=d+n).
Report graded length of the cokernel of actual section evaluation.
"""
from functools import lru_cache
from collections import defaultdict
from itertools import product
import sys,json

def partitions(n,cap=None):
 if n==0:
  yield ();return
 for a in range(min(n,cap if cap is not None else n),1-1,-1):
  for t in partitions(n-a,a):yield (a,)+t

def cells(sh):return tuple((i,j)for i,n in enumerate(sh)for j in range(n))

class Matrix:
 def __init__(self,p):self.b={};self.p=p
 def push(self,c):
  p=self.p;c={k:a%p for k,a in c.items()if a%p}
  while c:
   k=min(c);a=c[k]
   if k not in self.b:
    i=pow(a,-1,p);self.b[k]={q:v*i%p for q,v in c.items()};return
   for q,v in self.b[k].items():
    z=(c.get(q,0)-a*v)%p
    if z:c[q]=z
    elif q in c:del c[q]
 def __len__(self):return len(self.b)

def length(sh,d,p):
 Z=set(cells(sh));prev=Matrix(p);out=[]
 if not Z:return out
 jmax=max(j for i,j in Z)
 # target base generators A=a-us, x=u, y=us+v, z=-vs.
 mv=[[(1,0,0,0,1),(0,1,1,0,-1)],[(0,0,1,0,1)],[(0,1,1,0,1),(0,0,0,1,1)],[(0,1,0,1,-1)]]
 for e in range(40):
  H=Matrix(p)
  for c in prev.b.values():
   for mon in mv:
    w=defaultdict(int)
    for (i,j,k,l),v in c.items():
     for a,b,x,y,s in mon:
      if (i+a,j+b) in Z:w[i+a,j+b,k+x,l+y]+=v*s
    H.push(w)
  for j in range(min(d+e,jmax)+1):
   if (0,j) in Z:
    for i in range(e+1):H.push({(0,j,i,e-i):1})
  dim=sum(e+1-i for i,j in Z if i<=e)
  prev=H
  gap=dim-len(H);assert gap>=0
  out.append(gap)
  if not gap and e>=max(i for i,j in Z):return out
 raise ValueError((sh,d,p,out))

if __name__=='__main__':
 P=list(map(int,sys.argv[1:])) or [2,3,101]
 data=[]
 for n in range(1,5):
  for sh in partitions(n):
   for d in (-5,-4,-3,-2,-1,0,1,2):
    vals=[length(sh,d,p) for p in P]
    data.append(dict(parts=sh,d=d,vals=vals,lengths=list(map(sum,vals))))
 print(json.dumps(data))
