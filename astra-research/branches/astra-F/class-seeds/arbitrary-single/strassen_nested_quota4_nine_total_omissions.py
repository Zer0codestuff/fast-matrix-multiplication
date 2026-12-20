#!/usr/bin/env python3
"""Exact rank-five output capacity and eleven-slot compatibility with all ten-subfootprints."""
import json
from collections import Counter
from strassen_nested_quota4_nine_code_sat import bits,kron,echelon,reduce
F=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()]
G=[frozenset(row[2::3]) for row in F[8:]];O=[c for a,b,c in F[:7]]
X=json.load(open('strassen_nested_quota3_ten_d5_geometry_m0.json'));S=Counter();keep=[]
for i,(f,w,r) in enumerate(X):
 J=[];U=[]
 for e,m in enumerate(f):
  for v in bits(m):
   x=kron(O[e],v);U.append(x)
   if len(echelon(J+[x]))>len(J):J.append(x)
 B=echelon(J);assert len(B)==5 and len(U)==11
 for e,m in enumerate(f):
  p=set(bits(m));V=set().union(*(g for g in G if p<=g))
  assert all(reduce(B,kron(O[e],v))[0] for v in V-p)
 C=[reduce(B,x)[1] for x in U];d=min(sum((p&u).bit_count()%2 for u in C) for p in range(1,32));S[d,r]+=w
 print(i,w,'rectangle',r,'d_min',d,'12th slot impossible')
 if d>=3 and r<9:keep.append((f,w))
assert S=={(2,9):648,(3,8):324}
print(dict(S),'ordinary 11-slot survivors',keep)
# Capture only the action construction from the already executed eleven-slot census.
from pathlib import Path
src=Path('strassen_nested_quota3_ten_d5_geometry.py').read_text();g={};exec(src[:src.index('R=[(l,')],g)
Ten=g['D'];T0=g['T0'];M={}
for i,(f,w,d,s) in enumerate(Ten):
 f=tuple(f);S=[f];J={f}
 for x in S:
  for p,t in T0:
   k=[0]*7
   for e,m in enumerate(x):k[p[e]]=sum(1<<g['act'](z,t) for z in bits(m))
   k=tuple(k)
   if k not in J:J.add(k);S.append(k)
 assert len(J)==w
 assert not (J&M.keys())
 for x in J:M[x]=i
assert len(M)==12960
live={(i,c) for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_m0.json'))['cells']}
for f,w in keep:
 A=set()
 for e,m in enumerate(f):
  for z in bits(m):
   x=f[:];x[e]^=1<<z;A.add(M[tuple(x)])
 V={c for c in range(19) if all((i,c) in live for i in A)}
 print('11-footprint',f,'subfootprint reps',sorted(A),'surviving common codes',sorted(V),'weight',w)
 assert not V
print('all eleven-slot geometries excluded; any q4,k9 exterior minimum has exactly ten native omissions')
 
