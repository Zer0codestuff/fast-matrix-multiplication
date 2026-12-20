#!/usr/bin/env python3
"""Keep the physical singleton in the projected tiles, with all possible native gauges."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations
import json,sys
p='strassen_nested_quota4_nine_triangle_network_'
mode=sys.argv[1] if len(sys.argv)>1 else 'heaviest'
assert mode in ('heaviest','allpairs','both-singletons')
base=sys.argv[2] if len(sys.argv)>2 else 'csp_15deep'
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits']
C=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits']
G=Path('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines();assert len(G)==44
Gs=[set(map(int,l.split()[2::3])) for l in G[8:]]
P=defaultdict(set);T={}
for i,j,h,k,c,*q in (list(map(int,l.split())) for l in open(p+base+'_m0.txt')):
 if c!=15 or not q:continue
 f=D[i][0];H=[e for e,v in enumerate(f) if v.bit_count()>=2];S=[e for e,v in enumerate(f) if v.bit_count()==1]
 assert len(H)==3 and len(S)==2
 fixed=dict(zip(H,(j,h,k),strict=True)); V=[[g for g,A in enumerate(Gs) if (f[s].bit_length()-1) in A] for s in S];assert all(V)
 R=[]
 if mode!='both-singletons':
  pairs=list(combinations(H,2));pairs=sorted(pairs,key=lambda u:-(sum(f[e].bit_count() for e in u)))
  if mode=='heaviest':pairs=pairs[:1]
  for s,opts in zip(S,V,strict=True):
   R0=[]
   for g in opts:
    Z=[]
    for a,b in pairs:
     E=tuple(sorted((a,b,s)));L=fixed|{s:g};key=(i,E,tuple(L[e] for e in E));P[key].update(q);Z.append(key)
    R0.append(Z)
   R.append(R0)
 else:
  R0=[]
  for s0 in V[0]:
   for s1 in V[1]:
    L=fixed|dict(zip(S,(s0,s1),strict=True));Z=[]
    for a in H:
     E=tuple(sorted((a,*S)));key=(i,E,tuple(L[e] for e in E));P[key].update(q);Z.append(key)
    R0.append(Z)
  R.append(R0)
 T[i,j,h,k,c]=(q,R)
for l in G:print(l)
print(5)
for i in range(14,19):print(i,len(C[i]['weight3']),*C[i]['weight3'])
I={k:i for i,k in enumerate(sorted(P))}
for (i,E,g),e in I.items():
 q=sorted(P[i,E,g]);u=0
 for w in q:
  for k in range(len(C[15]['weight3'])):u|=1<<(w>>(5*k)&31)
 assert u and not (u&1)
 print(e,*E,*D[i][0],*g,u,4294967294,1,15,len(q),*q)
T={k:(q,[[[I[t] for t in s] for s in r] for r in R]) for k,(q,R) in T.items()}
Path(f'strassen_nested_quota4_nine_code15_singleton_{mode}_{base}_m0.map.json').write_text(json.dumps(list(T.items()),separators=(',',':'))+'\n')
