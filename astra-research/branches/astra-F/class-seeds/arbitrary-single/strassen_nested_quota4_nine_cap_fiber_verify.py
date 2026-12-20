#!/usr/bin/env python3
"""Independent column-factor replay of every full matrix in all hard F126 buckets."""
from collections import Counter
from functools import cache
from itertools import combinations,product
import json,operator
from functools import reduce
from pathlib import Path
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
H={tuple(f):(i,w) for i,(f,w,d,s) in enumerate(json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'])}
X=lambda v:reduce(operator.xor,v,0)
def bits(x):
 return [j for j in range(x.bit_length()) if x>>j&1]
def dy(a,b,n=4):return X(b<<(n*i) for i in bits(a))
O={X(dy(F[e][0],F[e][1]) for e in bits(v)):v for v in range(128)};assert len(O)==128
N=[{X(dy(g[j][0],g[j][1]) for j in bits(v)):v for v in range(128)} for g in G]
assert all(len(u)==128 for u in N)
@cache
def q(a,b):
 return tuple(min(dy(a>>(4*i)&15,b>>(4*j)&15)^u for u in O) for i,j in product(range(4),repeat=2))
@cache
def good(A):
 return frozenset(i for i,g in enumerate(N) if A in g)
@cache
def decomp(M):
 # Use each actual column combination as basis vector: independent of the C++ row pivots.
 Col=[0]*16
 for e,Z in enumerate(M):
  a,b,_=F[e]
  for i,j in product(range(4),repeat=2):
   if Z>>(4*i+j)&1:
    for h in bits(b):Col[4*j+h]^=a<<(4*i)
 U=set(Col)-{0};assert len(U) in (2,3)
 A,B=sorted(U)[:2];U={A,B,A^B};assert set(Col)<=(U|{0})
 E=set()
 for a,b in combinations(sorted(U),2):
  c=sum(1<<j for j,x in enumerate(Col) if x in (a,a^b));d=sum(1<<j for j,x in enumerate(Col) if x in (b,a^b))
  assert all(Col[j]==((a if c>>j&1 else 0)^(b if d>>j&1 else 0)) for j in range(16))
  assert c and d and c!=d and q(a,c)==q(b,d)
  for i,j in product(range(4),repeat=2):
   z=dy(a>>(4*i)&15,c>>(4*j)&15)^dy(b>>(4*i)&15,d>>(4*j)&15)
   assert z in O and O[z]==sum(((M[e]>>(4*i+j))&1)<<e for e in range(7))
  E.add(tuple(sorted(((a,c),(b,d)))))
 assert len(E)==3
 return sorted(E)
rows={}
for l in open('strassen_nested_quota4_nine_cap_fiber_bounds_m0.in'):
 i,w,*v=map(int,l.split());E=tuple(v[:3]);f=tuple(v[3:10]);ell=v[10];G0=tuple(v[11:]);assert H[f]==(i,w)
 rows[i,G0]=(E,f,ell)

def occ_trace(M,E,G0,f):
 return tuple((N[g][N0]>>j)&1 for e,g in zip(E,G0,strict=True) for p in bits(f[e]) for j,c in enumerate(G[g]) if c[2]==p for N0 in [M[e]])

def compatible(A,B,E):
 intervals=tuple(good(a^b) for j,(a,b) in enumerate(zip(A,B,strict=True)) if j not in E)
 return intervals if all(intervals) else None
stats=Counter();V=iter(Path('strassen_nested_quota4_nine_cap_fiber_refine_m0.buckets').read_text().splitlines())
for l in V:
 t,i,ell,g0,g1,g2,key,n=l.split();assert t=='bucket';i,ell,g0,g1,g2,n=map(int,(i,ell,g0,g1,g2,n));gau=(g0,g1,g2)
 E,f,x=rows[i,gau];assert ell==x
 I=tuple(dy(F[e][2],v) for e in E for v in bits(f[e]));assert len(I)==10
 L=[];span={0}
 for h in I:
  if h not in span:L.append(h);span|={h^u for u in span}
 assert len(L)==5
 C={X(L[j] for j in bits(v)):v for v in range(32)}
 def inc(w):return tuple((C[I0]&w).bit_count()%2 for I0 in I)
 U=[]
 for _ in range(n):
  p,*m=map(int,next(V).split());m=tuple(m);U.append((p,m));stats['matrices']+=1
 p0,M0=U[0]
 for p,M in U:
  a=tuple(u^v for u,v in zip(M,M0,strict=True))
  assert all(a[e] in N[g] for e,g in zip(E,gau,strict=True))
  assert occ_trace(a,E,gau,f)==inc(p^p0)
 V0=[(p,M,a,b,q(*a)) for p,M in U for a,b in decomp(M)]
 stats['buckets']+=1
 for (p,M,a,b,lab),(u,N0,c,d,lab2) in combinations(V0,2):
  if (p^u)!=ell or lab!=lab2:continue
  same={a,b}&{c,d}
  if len(same)!=1:continue
  T={a,b,c,d};assert len(T)==3
  if any(len({s[h] for s in T})!=3 for h in range(2)):continue
  ga=compatible(M,N0,E)
  if ga is None:continue
  stats['anchors']+=1
  J=[]
  for v,P,s,t,w in V0:
   if v in (p,u) or w==lab:continue
   if any(len({x[h] for x in T|{s,t}})!=5 for h in range(2)):continue
   gg=compatible(M,P,E)
   if gg is None:continue
   gs=tuple(f&g for f,g in zip(ga,gg,strict=True))
   if all(gs):J.append((v^p,s,t,w,gs))
  for tr in combinations(J,3):
   sp={0,ell};labels={lab};pts=T.copy();ok=True
   for v,s,t,w,gs in tr:
    if v in sp or w in labels or s in pts or t in pts:ok=False;break
    sp|={v^z for z in sp};labels.add(w);pts.update((s,t))
   if not ok or any(len({x[h] for x in pts})!=9 for h in range(2)):continue
   if any(X(v) for v in zip(*labels,strict=True)):continue
   if not all(set.intersection(*map(set,z)) for z in zip(*(g for *_,g in tr),strict=True)):continue
   stats['survivors']+=1
assert stats=={'buckets':216,'matrices':1464,'anchors':36},stats
print(dict(stats),'independent survivors',stats['survivors'])
