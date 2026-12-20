#!/usr/bin/env python3
import json,sys
from collections import defaultdict
from strassen_nested_quota4_nine_code_sat import xor,bits,kron,echelon,reduce
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];F=[tuple(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
source=sys.argv[1] if len(sys.argv)>1 else 'rectangle3'
which=set(map(int,sys.argv[2:]))
C={};Z=defaultdict(set)
for i,j,h,k,c,*q in (list(map(int,l.split())) for l in open(f'strassen_nested_quota4_nine_triangle_network_{source}_m0.txt')):
 if c!=17 or not q or (which and i not in which):continue
 if i not in C:
  f=D[i][0];E=[e for e,u in enumerate(f) if u.bit_count()>=2];m=f[E[0]]|f[E[1]]|f[E[2]];p=list(bits(m));assert len(p)==3
  J=[]
  for x in (kron(F[e][2],v) for e in range(7) for v in bits(f[e])):
   if len(echelon(J+[x]))>len(J):J.append(x)
  H=echelon(J);assert len(H)==len(J)==5
  A=[[reduce(H,kron(F[e][2],u))[1] for u in p[:2]] for e in E[:2]];U=0
  for w in range(32):
   a,b=[sum(((w&v).bit_count()%2)<<j for j,v in enumerate(R)) for R in A]
   if a and b and a!=b:U|=1<<w
  C[i]=f,E,U
 f,E,U=C[i];
 Q={sum(1<<(z>>(5*r)&31) for r in range(4)) for z in q};assert len(Q)==len(q) and all(v.bit_count()==4 for v in Q)
 total=len(Q);Q={v for v in Q if v&U}
 if not Q:continue  # others are explicitly out of the pinned-center sector
 print(i,len(Q),total,file=sys.stderr)
 print(i,*E,*f,j,h,k,len(Q),*sorted(Q))
