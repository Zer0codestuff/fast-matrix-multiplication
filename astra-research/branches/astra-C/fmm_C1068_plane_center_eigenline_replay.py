#!/usr/bin/env python3
"""Finite exact controls for the trace-plane saturation constraints (C1068)."""
from itertools import product,combinations
from random import Random

def rank(M,p):
 a=[[v%p for v in x] for x in M]; i=0
 for j in range(len(a[0])):
  k=next((k for k in range(i,len(a)) if a[k][j]),None)
  if k is None:continue
  a[i],a[k]=a[k],a[i]
  d=pow(a[i][j],-1,p)
  for k in range(i+1,len(a)):
   c=a[k][j]*d%p
   a[k]=[(x-c*y)%p for x,y in zip(a[k],a[i])]
  i+=1
 return i

def g(x,y,p):
 a,b,c=x; d,e,f=y
 return (a*d+(b*f+c*e)*pow(2,-1,p))%p

def j(x,y,p):
 a,b,c=x; d,e,f=y
 return ((b*f-c*e)*pow(2,-1,p)%p,(a*e-d*b)%p,(c*d-f*a)%p)

def wedge(x,y,p):
 return [(x[i]*y[k]-x[k]*y[i])%p for i,k in combinations(range(len(x)),2)]

rng=Random(1068)
for p in (3,5,7,11,101):
 proj=lambda n: ((0,)*i+(1,)+v for i in range(n) for v in product(range(p),repeat=n-i-1))
 if p<=11:
  pts=[v for v in proj(3) if g(v,v,p)]
 else:
  pts=[(1,rng.randrange(p),rng.randrange(p)) for _ in range(90)]
  pts=[v for v in pts if g(v,v,p)]
 count=0
 for _ in range(5):
  cs=None
  for _ in range(200):
   x=rng.sample(pts,4)
   if all(rank(t,p)==3 for t in combinations(x,3)):
    cs=x;break
  assert cs is not None
  aa=list(proj(4)) if p<=11 else [(1,*(rng.randrange(p) for _ in range(3))) for _ in range(250)]+[(0,*v) for v in cs]+[(0,1,rng.randrange(p),rng.randrange(p)) for _ in range(250)]
  for u,*v in aa:
   for sign in (-1,1):
    cols=[]
    for i in range(3):
     y=tuple(int(i==k) for k in range(3))
     row=[]
     for a in cs:
      if not u and not any(wedge(a,v,p)): continue # the deleted term itself need not satisfy this centre
      z=tuple(sign*u*yj-g(a,y,p)*vj for yj,vj in zip(j(a,y,p),v))
      row+=wedge(a,z,p)
     cols.append(row)
    assert rank(list(zip(*cols)),p)==3,(p,cs,u,v,sign,cols)
    count+=1
 print('F'+str(p),count,'full-rank modal stacks (both signs)',flush=True)
