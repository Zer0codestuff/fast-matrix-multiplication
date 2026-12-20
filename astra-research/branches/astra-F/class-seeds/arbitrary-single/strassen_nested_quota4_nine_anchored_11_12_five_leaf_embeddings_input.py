#!/usr/bin/env python3
import json
from functools import reduce
from operator import xor as X
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];G=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];L={tuple(t[:7]):t[12].bit_length()-1 for t in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt'))}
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
F='strassen_nested_quota4_nine_code13_five_leaf_comp_m0';Z='strassen_nested_quota4_nine_squares_five_leaf_comp_m0';A={};D={}
for path in (F+'.txt',F+'.resume.txt'):
 for l in open(path):
  i,j,a,b,c,p,q=map(int,l.split());k=i,j,(a,b,c);assert k not in D;D[k]=q;A[k]=p
assert len(D)==60024
T={(i,tuple(g)):(r3,r4) for i,g,(r3,r4) in json.load(open(Z+'.chart_values.json'))};Q={(i,j,tuple(g)):M for i,j,g,M in json.load(open(Z+'.chart_index.json'))};assert all(not(M&~A[k]) for k,M in Q.items())
C={int(i):R for i,R in json.load(open(Z+'.codes.json')).items()}
for i,j,r,L0 in json.load(open(Z+'.map.json')):
 for g in L0:
  g=tuple(g);x=D[i,r,g]&Q[i,r,g];A0,B0=T[i,g]
  for c,n in C[i]:
   if x.bit_count()<n:continue
   print(i,j,*g,c,L[tuple(G[i][0])],A0,B0,x)
