#!/usr/bin/env python3
"""Independent coefficientwise replay of rank-5 F8 and full rank-one coset census F2/F4."""
import json,itertools,collections
from pathlib import Path
from math import gcd
P=Path('C-FMM-1064-rank2-cut-companion-F2k-r5.json')
for q,irr in [(2,3),(4,7),(8,11)]:
 vals=range(q)
 def mul(x,y):
  o=0
  while y:
   if y&1:o^=x
   y>>=1; x<<=1
   if x&q:x^=irr
  return o
 T=[[mul(a,b)for b in vals]for a in vals]
 I=[0]+[next(b for b in vals if T[a][b]==1)for a in list(vals)[1:]]
 def sm(x):
  z=0
  for a in x:z^=a
  return z
 def sub(x,y):return [a^b for a,b in zip(x,y)]
 def combine(A,x):return [sm(T[c][a]for c,a in zip(x,L))for L in zip(*A)]
 def outer(x,y):return [T[a][b]for a,b in itertools.product(x,y)]
 def key(A):
  a,b,c,d,e,f,g,h,i=A
  return(a^e^i,c^d,b^g,f,h)
 if q in (2,4):
  L=collections.defaultdict(list)
  vx=[x for x in itertools.product(vals,repeat=3) if any(x) and next(a for a in x if a)==1]
  vy=[x for x in itertools.product(vals,repeat=3) if any(x)]
  for a,b in itertools.product(vx,vy):
   A=outer(a,b);L[key(A)].append(A)
  D=[0]*q**4;h=collections.Counter()
  maxsize=max(map(len,L.values()))
  for k,g in L.items():
   h[len(g)]+=1
   if len(g)>=5:
    for s in itertools.combinations(g,5):
     A=[sub(a,s[0])for a in s[1:]]
     sol={tuple(combine(A,x))for x in itertools.product(vals,repeat=4)}
     if len(sol)==q**4:
      print(q,'rank-5 witness',s)
      break
    else:continue
    break
  else: print(q,'no rank-5 witness')
  print(q,'dyads',len(vx)*len(vy),'zero-fiber',len(L.get((0,0,0,0,0),[])),'max',maxsize,'counts',dict(sorted(h.items())))
 if q==8:
  z=json.loads(P.read_text())
  G=[outer(*t)for t in z['factors']]
  assert all(key(a)==tuple(z['coset'])for a in G)
  diffs=[sub(a,G[0])for a in G[1:]]
  Z={tuple(combine(diffs,x)):x for x in itertools.product(vals,repeat=4)}
  assert len(Z)==q**4
  output=[]
  for a,b,c,d in itertools.product(range(2),repeat=4):
   if a+b+c+d!=1:continue
   v=(a^d,c,b,b,d,0,c,0,a)
   x=Z[v];u=[sm(x),*x]
   assert tuple(combine(G,u))==v
   output.append(u)
  print(q,'replay 36 coefficients',output)
