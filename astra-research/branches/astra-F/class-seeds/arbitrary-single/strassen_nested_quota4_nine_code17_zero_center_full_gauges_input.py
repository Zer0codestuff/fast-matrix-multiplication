#!/usr/bin/env python3
import json
from collections import defaultdict
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits']
L={(i,c) for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_m0.json'))['cells']}
T={}
for i,j,h,k,*q in (list(map(int,l.split())) for l in open('strassen_nested_quota4_nine_code17_zero_relaxed_center_charts_m0.txt')):
 if q and (i,17) in L:T[i,j,h,k]=set(q)
Z=defaultdict(set)
for i,j,h,k,c,*q in (list(map(int,l.split())) for l in open('strassen_nested_quota4_nine_triangle_network_join_m0.txt')):
 if c!=17 or (i,j,h,k) not in T:continue
 for z in q:
  m=sum(1<<(z>>(5*j)&31) for j in range(4));assert m.bit_count()==4
  if m in T[i,j,h,k]:Z[i,j,h,k].add(m)
for (i,j,h,k),Q in sorted(Z.items()):
 if not Q:continue
 f=D[i][0];E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
 print(i,*E,*f,j,h,k,len(Q),*sorted(Q))
