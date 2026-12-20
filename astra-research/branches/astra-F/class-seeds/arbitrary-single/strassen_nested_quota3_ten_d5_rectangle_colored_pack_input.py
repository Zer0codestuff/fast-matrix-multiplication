#!/usr/bin/env python3
"""Prepare exact GF2 trace masks and augmented within-class patterns."""
import json,itertools
from pathlib import Path
from collections import defaultdict,Counter
from strassen_nested_quota4_nine_code_sat import xor,bits,kron,echelon,reduce
P=Path('.');A0='strassen_nested_quota3_ten_d5_rectangle_colored_pack_m0'
F=[tuple(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
Q=json.load(open('strassen_nested_quota3_ten_d5_geometry_m0.json'))
N={tuple(f):i for i,(f,w,d) in enumerate(Q)}
E={}
for i,(f,w,area) in enumerate(Q):
 if area!=9:continue
 S=[(e,p) for e in range(7) for p in bits(f[e])];J=[]
 for x in (kron(F[e][2],p) for e,p in S):
  if len(echelon(J+[x]))>len(J):J.append(x)
 H=echelon(J);C=[reduce(H,kron(F[e][2],p))[1] for e,p in S];assert len(J)==5 and len(S)==11
 complete=[]
 for I in itertools.combinations(range(7),3):
  if xor(F[e][2] for e in I):continue
  q=f[I[0]]&f[I[1]]&f[I[2]]
  for a,b in itertools.combinations(bits(q),2):
   if a^b<=b or not q>>(a^b)&1:continue
   R=[j for j,(e,p) in enumerate(S) if e in I and p in (a,b,a^b)];assert len(R)==9
   u=[p for p in range(1,32) if all(not ((p&C[j]).bit_count()%2) for j in R)];assert len(u)==1;complete+=u
 assert len(complete)==1
 def raw(p):return sum(((p&v).bit_count()%2)<<j for j,v in enumerate(C))
 B=echelon(raw(1<<j) for j in range(5));assert len(B)==5 and reduce(B,raw(complete[0]))==(0,complete[0]);E[i]=(B,complete[0],w)
assert set(E)=={0,2,3,4}
R=defaultdict(Counter)
for l in open('strassen_nested_quota3_ten_d5_gauged_rank2_fast_m0.txt'):
 tag,*t=l.split();v=list(map(int,t))
 if tag=='profile':i=N[tuple(v[:7])]
 elif i in E:
  assert tag=='gauge';R[i][tuple(v[7:])]+=1

# GL(2,2) on the quotient K/U; translations within each bucket are just changes of its base endpoint.
GL=[(0,a,b,a^b) for a,b in itertools.permutations(range(1,4),2)]
Pc=[];T=defaultdict(set)
for idx,(w,w2,w3,*L) in enumerate(list(map(int,l.split())) for l in open('strassen_nested_quota3_ten_rank5_full_rectangle_parity_checked_m0.txt')):
 H=defaultdict(list)
 for x in L:H[x&7].append(x>>3)
 P0=[tuple(t) for t in H.values() if len(t)>=2]
 profiles=set()
 for g in GL:
  V=[]
  for h in P0:
   Z=[g[x] for x in h];V.append(min(tuple(sorted(x^a for x in Z)) for a in Z))
  V=tuple(sorted(V,key=lambda x:(-len(x),x)));T[V].add(idx);profiles.add(V)
 Pc.append((idx,w,w2,w3,sorted(profiles)))
assert len(Pc)==119
print(len(T))
J0={t:j for j,t in enumerate(sorted(T))}
for u,j in sorted(J0.items(),key=lambda x:x[1]):
 print(j,len(u),*(v for t in u for v in (len(t),*t)))

# First index repeated compressed raw-atlas masks by permitted ambiguity extension.
S=json.load(open('strassen_nested_quota3_ten_d5_gauged_augmentations_m0.json'));G=defaultdict(Counter)
for i,(f,w,ng,nd,opts) in enumerate(S):
 if i not in E:continue
 assert w==E[i][2] and len(R[i])==nd and sum(R[i].values())==ng
 B,ell,w=E[i]
 C={r:reduce(B,r) for q in R[i] for r in q}
 for j,(aug,g) in enumerate(opts):
  if not g:continue
  a,b,_=aug;assert a^b==aug[2];W={0:0,a:1,b:2,a^b:3}
  for q,count in R[i].items():
   Z=tuple(sorted((W[u]<<5)|v for r in q if r for u,v in (C[r],) if u in W));assert len(Z)==len(set(Z));
   if not Z:continue
   # Any valid rank-two rectangle correction with physical evaluation must be this kernel word.
   assert all(v>=32 or v==ell for v in Z),(i,j,ell,Z)
   if len(echelon(Z))<3:continue
   G[ell,Z][i,j]+=count
print('unique profile types',len(T),'unique compressed mask rows',len(G),file=__import__('sys').stderr)
Pr=[]
for j,((ell,Z),h) in enumerate(sorted(G.items())):
 print(j,ell,len(Z),*Z)
 Pr.append((j,ell,Z,sorted((i,k,v) for (i,k),v in h.items())))
Path(A0+'.map.json').write_text(json.dumps({'codes':Pc,'profiles':[(j,V,sorted(T[V])) for V,j in J0.items()],'masks':Pr},separators=(',',':'))+'\n')
