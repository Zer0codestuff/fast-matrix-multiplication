#!/usr/bin/env python3
import json,sys
from collections import defaultdict
P='strassen_nested_quota4_nine_joint_triangle_shared_full_m0.in'
M=sys.argv[1] if len(sys.argv)>1 else 'strassen_nested_quota4_nine_triangle_network_maps_m0.txt'
C=set(map(int,sys.argv[2:])) or set(range(14,19))
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits']
B=defaultdict(list)
for i,j,h,k,c,*q in (list(map(int,l.split())) for l in open(M)):
 if q and c in C:B[i,j,h,k].append((c,q))
with open(P) as f:
 G=open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines();assert len(G)==44 and int(G[7])==36
 for l in G:print(l)
 print(5)
 for i in range(14,19):print(i,len(D[i]['weight3']),*D[i]['weight3'])
 for l in f:
  r=list(map(int,l.split()));t=r[0],*r[11:14]
  if t not in B:continue
  q=B.pop(t)
  assert all(r[14]>>((z>>(5*i))&31)&1 for c,V in q for z in V for i in range(len(D[c]['weight3'])))
  print(*r,len(q),*(u for c,Q in q for u in (c,len(Q),*Q)))
assert not B
