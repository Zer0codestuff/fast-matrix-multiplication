#!/usr/bin/env python3
import json,sys
from functools import reduce
from operator import xor as X
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];G=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits']
B={}
P=sys.argv[1] if len(sys.argv)>1 else 'strassen_nested_quota4_nine_joint_triangle_pilot_m0'
for l in open(P+'.in'):
 i,e,f,g,*t=map(int,l.split());H=tuple(t[7:10]);assert (i,H) not in B;B[i,H]=t[10:12]
C={}
for i,j,h,k,*q in (map(int,l.split()) for l in open(P+'.txt')):C[i,(j,h,k)]=q
assert C.keys()==B.keys()
Q={i for i,G in C};L={i:[] for i in Q}
for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_m0.json'))['cells']:
 if i in L and c>=14:L[i].append(c)
print(5)
for i in range(14,19):
 q=D[i]['quotient'];T=[]
 for u in range(512):
  w=u.bit_count()
  if not 3<=w<=4 or reduce(X,(q[j] for j in range(9) if u>>j&1),0):continue
  T.append((u,w-3))
 print(i,len(T),*(r for t in T for r in t))
for (i,g),q in sorted(C.items()):
 a,b=B[i,g]
 for c in L[i]:print(i,*g,c,a,b,len(q),*q)
