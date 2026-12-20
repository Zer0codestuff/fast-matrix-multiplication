"""Exact 5D rank-one palette charts in four-by-five physical matrices."""
from itertools import product,permutations
from collections import Counter
import json
from pathlib import Path
def echelon(V):
 R={}
 for v in V:
  while v:
   p=v.bit_length()-1
   if p not in R:R[p]=v;break
   v^=R[p]
 return R
def reduce(r,v):
 for p in sorted(r,reverse=True):
  if v>>p&1:v^=r[p]
 return v
def space(V):
 R={0}
 for x in V:R|={x^y for y in R}
 return tuple(sorted(R))
def support(C):
 R=echelon(C)
 I=[i for i in range(5)if i not in R]
 def f(z):
  x=reduce(R,z)
  return sum(((x>>j)&1)<<i for i,j in enumerate(I))
 return tuple(f(1<<j)for j in range(5)),len(I)
def dy(a,b,n):return sum(b<<(n*i)for i in range(5)if a>>i&1)
def mask(C,M):
 return tuple(sorted(M[x]for x in C))
perm=[tuple(sum(1<<p[j]for j in range(5)if x>>j&1)for x in range(32))for p in permutations(range(5))]
U=(1,2,4,8,16)
C={space(v)for i in (0,1,2)for v in product(range(1,32),repeat=i)}
C={c for c in C if len(c)<=4 and all(u not in c for u in U)}
A={c for c in C if len(c)>=2}
S=set(product(A,C));classes=[];shape=Counter();geoms=Counter()
while S:
 a,b=min(S);orb={(mask(a,p),mask(b,p))for p in perm};S-=orb
 A0,da=support(a);B0,db=support(b)
 V=[dy(u,v,db)for u,v in zip(A0,B0)]
 if len(echelon(V))!=5:continue
 D={}
 for m in range(32):
  w=0
  for i,t in enumerate(V):
   if m>>i&1:w^=t
  D[w]=m
 R=[(u,v,D[dy(u,v,db)])for u,v in product(range(1,1<<da),range(1,1<<db))if dy(u,v,db) in D]
 L=[]
 for s in range(1,32):
  inside=[t for t in R if (s&t[2]).bit_count()%2==0]
  if len(echelon(w for _,_,w in inside))!=4:continue
  out=[t for t in R if (s&t[2]).bit_count()%2==1]
  L.append((s,inside,out))
  geoms[(da,db,len(out),len({u for u,v,w in out}),len({v for u,v,w in out}),len(echelon(w for u,v,w in out)))]+=1
 shape[da,db]+=1
 classes.append(dict(ra=a,rb=b,rows=A0,cols=B0,support=[da,db],hyperplanes=L))
print('normalized basis chart counts',sorted(shape.items()))
print('outside geometry counts (A supp,B supp,#tag,#row,#col,span)',sorted(geoms.items()))
Path('binary425-D345-five-dimensional-color-kernel-atlas.json').write_text(json.dumps(classes,separators=(',',':'))+'\n')
