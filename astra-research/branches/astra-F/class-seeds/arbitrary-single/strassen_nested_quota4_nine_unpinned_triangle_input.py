#!/usr/bin/env python3
"""Necessary rank-three projection for any triangular quotient relation, no literal anchor."""
from collections import defaultdict
from itertools import product
import json
from strassen_nested_quota4_nine_code_sat import bits
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];L={int(i):(int(a),int(b)) for i,w,a,b in (l.split() for l in open('strassen_nested_quota4_nine_line_rank_bounds_m0.txt'))}
A3={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank3_outer_incidence_bound.json'))['orbits']}
G=[set(map(int,l.split()[2::3])) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[8:]]
C={i for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_gauge_embeddings_m0.txt')) if u and c!=13};F={i:tuple(D[i][0]) for i in C};E={i:tuple(e for e,v in enumerate(F[i]) if v.bit_count()>=2) for i in C}
assert all(len(e)==3 for e in E.values()),E
B=defaultdict(int)
for i,r,v,a,x,b,y,c,z in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt')):
 if i in E and r==3 and (a,b,c)==E[i]:B[i,x,y,z]|=1<<v
for i in sorted(C):
 mask=A3[F[i]]&L[i][0]
 for g in product(*([j for j,U in enumerate(G) if set(bits(F[i][e]))<=U] for e in E[i])):
  m=mask&~B[i,*g]
  if m:print(i,0,0,0,0,0,0,*E[i],*F[i],*g,m)
