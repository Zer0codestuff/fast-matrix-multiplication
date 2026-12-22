#!/usr/bin/env python3
"""Exploratory n<28 zero circuits through recompression/flip/cancellation paths."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import random,json,sys
from zero_packet_star_recompress import proof,compass
P=Path(__file__).parent
rng=random.Random(92127)
def canon(L):
 return tuple(sorted(x for x,n in Counter(t for t in L if all(t)).items() if n%2))
def rewrite(T,d,axis,p):
 chart=defaultdict(list)
 other=[j for j in range(3) if j!=axis]
 for t in T:chart[t[axis]].append(tuple(t[i] for i in other))
 G=[]
 for a,L in chart.items():
  F=compass(L,d[other[1]])
  V=rng.choice(F[1:]) if len(F)>1 and rng.random()<p else F[0]
  for x,y in V:
   t=[0]*3
   for i,z in zip([axis,*other],[a,x,y]):t[i]=z
   G.append(tuple(t))
 return canon(G)
def flip(T):
 poss=[]
 for j in rng.sample(range(3),3):
  chart=defaultdict(list)
  for i,t in enumerate(T):chart[t[j]].append(i)
  for k in chart.values():
   for l,m in combinations(k,2):
    if any(T[l][u]!=T[m][u] for u in range(3) if u!=j):
     poss.append((j,l,m))
 if not poss:return T
 j,l,m=rng.choice(poss)
 a,b=[i for i in range(3) if i!=j]
 if rng.getrandbits(1):a,b=b,a
 x,y=list(T[l]),list(T[m]);x[a]^=y[a];y[b]^=x[b]
 Q=list(T);Q[l]=tuple(x);Q[m]=tuple(y)
 return canon(Q)
A=json.loads((P/'dual_fano_short_packet_result.json').read_text())
D=json.loads((P/'fano_zero_packet_certificate_result.json').read_text())
src=[(A['terms'],A['shape'],'dual Fano 28'), (D['Fano_terms'],D['Fano']['shape'],'Fano 28')]
for f in P.glob('zero_packet_cp7_width6_relation*.json'):
 V=json.loads(f.read_text());src.append((V['terms'],[7,len(V['B']),len(V['C'])],f.stem))
f=P/'zero_packet_cp8_affine_chart0_minfrom39.json'
if f.exists():
 V=json.loads(f.read_text());src.append((V['terms'],[8,len(V['B']),len(V['C'])],'AG CP8 28'))
if len(sys.argv)>2 and sys.argv[2]=='ag':src=src[-1:]
tries=int(sys.argv[1]) if len(sys.argv)>1 else 180
for tt,d,tag in src:
 t0=canon(map(tuple,tt))
 c=proof(d)
 assert c(t0)
 seen={}
 for j in range(tries):
  T=rewrite(t0,d,rng.randrange(3),rng.choice((0.2,0.4,0.7,1))) if j%2 else t0
  for k in range(128):
   if len(T)<12:break
   if len(T)<28 and T not in seen:
    seen[T]=c(T)
    if seen[T]:
     V=dict(shape=d,source=tag,length=len(T),terms=T,round=j,step=k)
     print(json.dumps(V),flush=True)
     (P/'zero_packet_smaller_star_obstruction.json').write_text(json.dumps(V,indent=2)+'\n')
     sys.exit()
   T=flip(T) if rng.random()<.97 else rewrite(T,d,rng.randrange(3),rng.choice((0.2,.7,1)))
 print(tag,'negative_shapes',dict(sorted(Counter(map(len,seen)).items())),flush=True)
