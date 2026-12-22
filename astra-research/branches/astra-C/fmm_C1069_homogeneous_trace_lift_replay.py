#!/usr/bin/env python3
"""Independent all-prime fixtures for C1068/69: actual kernel and trace stacks."""
from itertools import product,combinations,permutations
from random import Random
from fmm_C1068_plane_center_eigenline_replay import rank
# fmm_C1068 additionally prints its odd-field replay on import.
Z=(0,0,0)
def pv(v,al,p):
 k=next(i for i,x in enumerate(al) if x)
 return tuple((v[j]-v[k]*al[j]*pow(al[k],-1,p))%p for j in range(4) if j!=k)
def wi(x,y,p):
 return [(x[i]*y[j]-x[j]*y[i])%p for i,j in combinations(range(len(x)),2)]
def W4(rows,p):
 return [sum(((-1)**sum(a[i]>a[j] for i,j in combinations(range(3),2)))*rows[0][ds[a[0]]]*rows[1][ds[a[1]]]*rows[2][ds[a[2]]] for a in permutations(range(3)))%p for ds in combinations(range(4),3)]
def L(al,v):
 a,b,c,_=al;x,y,z=v
 return (b*z,-b*x+a*y,-a*z,a*x+c*y)
def maskker(al,p):
 a,b,c,d=[pv(tuple(int(i==j) for j in range(4)),al,p) for i in range(4)]
 M=[(tuple((x+y)%p for x,y in zip(a,d)),c,tuple(-x for x in b)),(b,d,Z),(tuple(-x for x in c),Z,a)]
 g=[pv(L(al,tuple(int(i==j) for j in range(3))),al,p) for i in range(3)]
 assert rank(g,p)==3,(al,g)
 for r in M:
  assert all(sum(x)%p==0 for x in zip(*(wi(a,b,p) for a,b in zip(r,g)))),(al,M,g)
def proj(n,p):
 for i in range(n):
  for v in product(range(p),repeat=n-i-1):
   yield (0,)*i+(1,)+v
def tr3(v,p): return (*v,-v[0]%p)
def det(a,p):return (a[0]*a[3]-a[1]*a[2])%p
def ps(v,p):
 z=pow(next(x for x in v if x),-1,p)
 return tuple(x*z%p for x in v)
for p in (2,3,5,7,11,101):
 rng=Random(692+p);q=p if p<20 else 9
 S=[tr3(v,p) for v in proj(3,q) if det(tr3(v,p),p)]
 for al in S: maskker(al,p)
 triple=0; tested=0; polar=0; quadrup=0
 sets=list(combinations(S,3)) if p<=3 else [tuple(rng.sample(S,3)) for _ in range(100)]
 for C in sets:
  if rank([a[:3] for a in C],p)<3:continue
  triple+=1
  polar+=any((2*a[0]*b[0]+a[2]*b[1]+a[1]*b[2])%p for a,b in combinations(C,2))
  for s in proj(4,q):
   if s in C and any((2*a[0]*b[0]+a[2]*b[1]+a[1]*b[2])%p for a,b in combinations(C,2)):continue
   if ((s[0]+s[3])%p) and det(s,p):continue
   V=[]
   for j in range(3):
    v=tuple(int(i==j) for i in range(3));V.append(sum((W4((a,s,L(a,v)),p) for a in C),[]))
   assert rank(list(zip(*V)),p)==3,(p,C,s,V)
   tested+=1
 if p==2: assert polar==triple and triple>0
 print('p',p,'unit kernels',len(S),'independent triples',triple,'nonorthogonal',polar,'forced thirds',tested,flush=True)
