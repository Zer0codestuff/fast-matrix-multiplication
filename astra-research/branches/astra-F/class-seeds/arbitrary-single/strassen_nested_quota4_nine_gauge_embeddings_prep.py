#!/usr/bin/env python3
"""Geometry/gauge finite input: rank-two actual external pairs, and per-line forbidden triples."""
import json
from pathlib import Path
from collections import defaultdict
from strassen_nested_quota3_nine_code_utility import bits
G=[set(map(int,l.split()[2::3])) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[8:]]
A={tuple(f):(i,w) for i,f,w,d,s in json.load(open('strassen_nested_quota4_nine_geometry_m0.json'))['orbits']}
R=defaultdict(set);i=None
for l in open('strassen_nested_quota3_nine_d5_raw_pair_options_m0.txt'):
 h,*s=l.split();v=list(map(int,s))
 if h=='profile':i=A[tuple(v[:7])][0]
 elif v[5]==0:R[i].add(tuple(v[6:]))
T=defaultdict(list)
for l in open('strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt'):
 i,*z=map(int,l.split());T[i].append(z)
B=defaultdict(list)
for i,w,c,m,y in (list(map(int,l.split())) for l in open('strassen_nested_quota4_nine_incidence_embeddings_rank4_all_triple_m0.txt')):
 if y:B[i].append(c)
C=Path('strassen_nested_quota4_nine_incidence_embeddings_rank4_line_m0.in').read_text().splitlines();n=int(C[0]);Q=C[:n+1]
I={i:(w,a,b,r) for i,w,a,b,r,t in (list(map(int,l.split())) for l in C[n+1:])}
with open('strassen_nested_quota4_nine_gauge_embeddings_m0.in','w') as f0:
 print('\n'.join(Q),file=f0)
 for f,(i,w) in A.items():
  w0,a,b,r=I[i];assert w0==w
  print(i,w,a,b,r,0,len(B[i]),*B[i],len(R[i]),len(T[i]),file=f0)
  print(*(sum(1<<j for j,g in enumerate(G) if set(bits(m))<=g) for m in f),file=f0)
  for s in sorted(R[i]):print(*s,file=f0)
  for s in T[i]:print(*s,file=f0)
print('geometries',len(A),'exact rank2 gauge lattices',sum(map(len,R.values())),'line/covariant forbiddances',sum(map(len,T.values())))
