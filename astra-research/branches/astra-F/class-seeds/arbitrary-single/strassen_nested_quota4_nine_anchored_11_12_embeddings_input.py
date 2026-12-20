#!/usr/bin/env python3
import json
from functools import reduce
from operator import xor as X
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];G=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits']
L={tuple(t[:7]):t[12].bit_length()-1 for t in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt'))}
print(2)
for i in [11,12]:
 q=D[i]['quotient'];T=[]
 for u in range(512):
  w=u.bit_count()
  if not 2<=w<=4 or reduce(X,(q[j] for j in range(9) if u>>j&1),0):continue
  k=3 if w==2 else 0 if w==3 else 2 if u&1 and not(u&2) else 1
  T.append((u,k))
 T.sort(key=lambda t:(t[1]!=3,t[0]));assert T[0]==(3,3)
 print(i,3,len(T),*(r for t in T for r in t))
F='strassen_nested_quota4_nine_anchored_11_12_three_leaf_m0';D={(i,j,a,b,c):Q for i,j,a,b,c,P,Q in (map(int,l.split()) for l in open(F+'.txt'))};C={int(i):R for i,R in json.load(open(F+'.codes.json')).items()}
for i,j,L0 in json.load(open(F+'.charts.json')):
 for g,m,A,B in L0:
  x=D[i,j,*g]
  for c,n in C[i]:
   if x.bit_count()<n:continue
   print(i,j,*g,c,L[tuple(G[i][0])],A,B,x)
