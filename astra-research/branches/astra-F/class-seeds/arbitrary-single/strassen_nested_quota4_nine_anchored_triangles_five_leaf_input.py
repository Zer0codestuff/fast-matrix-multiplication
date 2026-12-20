#!/usr/bin/env python3
"""Literal duplicate anchors plus necessary native triangle/replacement traces."""
from collections import defaultdict
from itertools import product
import json
from pathlib import Path
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];bits=lambda x:[i for i in range(x.bit_length()) if x>>i&1]
L={int(i):(int(a),int(b)) for i,w,a,b in (l.split() for l in open('strassen_nested_quota4_nine_line_rank_bounds_m0.txt'))}
A3={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank3_outer_incidence_bound.json'))['orbits']}
A4={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank4_outer_incidence_bound.json'))['orbits']}
I={tuple(t[:7]):t[12].bit_length()-1 for t in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt'))}
F={i:tuple(f) for i,(f,w,d,s) in enumerate(D)}
T=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits']
C=defaultdict(list)
for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_gauge_embeddings_m0.txt')):
 if u and 1<=c<=9 and sum(bool(x) for x in F[i])==5:
  n=sum(bool(z&1) for z in T[c]['weight3']);assert n>0;C[i].append((c,n))
assert len(C)==15
E={i:tuple(e for e,v in enumerate(F[i]) if v.bit_count()>=2) for i in C};W={F[i]:i for i in C}
B=defaultdict(int);B4=defaultdict(int)
for i,r,v,a,x,b,y,c,z in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt')):
 if i in E and (a,b,c)==E[i]:(B if r==3 else B4)[i,x,y,z]|=1<<v
A=defaultdict(set)
for l in open('strassen_nested_quota3_nine_d5_raw_pair_options_m0.txt'):
 tag,_,u=l.partition(' ')
 if tag=='profile':i=W.get(tuple(map(int,u.split()[:7])))
 elif i is not None:
  a,b,c,d,p,res,*g=map(int,u.split())
  if not res:A[i].add((a,b,c,d,p,*g))
assert set(A)==set(C)
J={};N=0
with Path('strassen_nested_quota4_nine_anchored_triangles_five_leaf_m0.in').open('w') as fp:
 for i in sorted(A):
  ell=I[F[i]];assert 0<ell<32
  for j,(a,b,c,d,p,*m) in enumerate(sorted(A[i])):
   D0=[]
   for g in product(*(bits(m[e]) for e in E[i])):
    mask=A3[F[i]]&L[i][0]&~B[i,*g]
    need=sum(1<<p for p in bits(mask) if mask>>(p^ell)&1)
    if not need:continue
    print(i,j,a,b,c,d,ell,*E[i],*F[i],*g,need,file=fp)
    D0.append((g,need,A4[F[i]]&L[i][1]&~B4[i,*g]));N+=1
   J[i,j]=D0
print('new geometries',len(C),'code cells',sum(len(v) for v in C.values()),'exact anchors',sum(len(g) for g in A.values()),'tuples',N,'viable anchors before projection',sum(bool(x) for x in J.values()))
Path('strassen_nested_quota4_nine_anchored_triangles_five_leaf_m0.charts.json').write_text(json.dumps([(i,j,L) for (i,j),L in J.items()],separators=(',',':'))+'\n')
Path('strassen_nested_quota4_nine_anchored_triangles_five_leaf_m0.codes.json').write_text(json.dumps(C,separators=(',',':'))+'\n')
