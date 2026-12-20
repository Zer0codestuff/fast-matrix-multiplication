#!/usr/bin/env python3
"""Occupancy code 13, with literal anchors: list each viable plane-covariance chart."""
from collections import Counter,defaultdict
from itertools import combinations,product
import json
from pathlib import Path
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];bits=lambda x:[i for i in range(x.bit_length()) if x>>i&1]
L={int(i):(int(a),int(b)) for i,w,a,b in (l.split() for l in open('strassen_nested_quota4_nine_line_rank_bounds_m0.txt'))}
A4={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank4_outer_incidence_bound.json'))['orbits']}
I={tuple(t[:7]):t[12].bit_length()-1 for t in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt'))}
F={i:tuple(f) for i,(f,w,d,s) in enumerate(D)}
REP=[tuple(map(int,l.split())) for l in open('strassen_nested_quota4_nine_cap_anchor_reps_m0.in')]
E={i:tuple(e for e,v in enumerate(F[i]) if v) for i,j in REP}
B=defaultdict(int)
for i,r,v,a,x,b,y,c,z in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt')):
 if i not in E or r!=4:continue
 assert (a,b,c)==E[i]
 B[i,x,y,z]|=1<<v

def sp(v):
 S={0}
 for x in v:S|={y^x for y in S}
 return frozenset(S)
P=[s for s in {sp(v) for v in combinations(range(1,32),3)} if len(s)==8];assert len(P)==155
C=defaultdict(list)
for i in E:
 ell=I[F[i]];assert 0<ell<32
 for S in P:
  if ell in S:continue
  off=sum(1<<u for u in S if u)
  for v in range(1,32):
   if v in S or (ell^v) in S:continue
   need=sum(1<<(v^u) for u in S if u)
   full=off|need|sum(1<<(v^ell^u) for u in S if u)
   C[i].append((off,need,full))
 assert len(C[i])==1920
A=defaultdict(list)
for l in open('strassen_nested_quota4_nine_cap_anchors_m0.txt'):
 i,a,b,c,d,p,*m=map(int,l.split());A[i].append(m)
res=[]
for i,j in REP:
 live=[];worst=0;allcount=0
 for g in product(*(bits(A[i][j][e]) for e in E[i])):
  mask=A4[F[i]]&L[i][1]&~B[i,*g]
  T={(off,need) for off,need,full in C[i] if not(full&~mask)}
  if T:live.append((g,sorted(need for off,need in T)));worst=max(len(T),worst)
  allcount+=1
 print(i,j,'live gauges',len(live),'of',allcount,'max maps',worst,flush=True)
 res.append((i,j,E[i],I[F[i]],sorted(set(need for g,R in live for need in R)),live))
Path('strassen_nested_quota4_nine_cap_plane_geometry_m0.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
print('total viable charts',sum(len(R) for i,j,E,ell,R,L in res))
