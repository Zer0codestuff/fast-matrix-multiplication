#!/usr/bin/env python3
import json,sys
from pathlib import Path
from collections import defaultdict,Counter
from strassen_nested_quota4_nine_code_sat import xor,bits,kron,echelon,reduce,dy
from strassen_nested_quota3_nine_code_utility import rank
D=Path('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines();F=[tuple(map(int,l.split())) for l in D[:7]];G=[]
for l in D[8:]:
 p=list(map(int,l.split()));G.append(list(zip(p[::3],p[1::3],p[2::3])))
H0=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];L={(i,c) for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_m0.json'))['cells']}
Z=defaultdict(set);C={};src=sys.argv[1] if len(sys.argv)>1 else 'fourleaf'
code=int(sys.argv[2]) if len(sys.argv)>2 else 17
for i,j,h,k,c,*q in (list(map(int,l.split())) for l in open(f'strassen_nested_quota4_nine_triangle_network_{src}_m0.txt')):
 if c!=code or (i,c) not in L or not q:continue
 if i not in C:
  f=H0[i][0];E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
  J=[]
  for x in (kron(F[e][2],v) for e in range(7) for v in bits(f[e])):
   if len(echelon(J+[x]))>len(J):J.append(x)
  H=echelon(J);A=[[reduce(H,kron(F[e][2],u))[1] for u in bits(f[e])] for e in E];C[i]=f,E,A
 f,E,A=C[i]
 for p in {z>>(5*r)&31 for z in q for r in range(4 if code==17 else 6)}:
  V=[sum(((p&v).bit_count()%2)<<j for j,v in enumerate(R)) for R in A]
  if not any(V):continue
  e=next((v for v in range(3) if V[v].bit_count()>=2 and f[E[v]].bit_count()==3),None);assert e is not None
  g=(j,h,k)[e];W0=G[g];I={v:j for j,(a,b,v) in enumerate(W0)}
  for w in range(128):
   if any((w>>I[t]&1)!=(V[e]>>r&1) for r,t in enumerate(bits(f[E[e]]))):continue
   M=xor(dy(a,b,4) for j,(a,b,c0) in enumerate(W0) if w>>j&1);d=rank(M>>(4*r)&15 for r in range(4))
   if 2<=d<=3:Z[E[e]].add(M)
for e in range(7):
 print(e,len(Z[e]),*sorted(Z[e]));print('outer anchor leaf',e,'rank2/3 matrices',len(Z[e]),'rank counts',dict(Counter(rank(M>>(4*r)&15 for r in range(4)) for M in Z[e])),file=sys.stderr)
