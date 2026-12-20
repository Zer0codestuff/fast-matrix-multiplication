#!/usr/bin/env python3
"""Apply the F132 tile test to code 13 on the remaining three-leaf footprints."""
from collections import Counter,defaultdict
from itertools import combinations,product
import json
from pathlib import Path
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];bits=lambda x:[i for i in range(x.bit_length()) if x>>i&1]
L={int(i):(int(a),int(b)) for i,w,a,b in (l.split() for l in open('strassen_nested_quota4_nine_line_rank_bounds_m0.txt'))}
A4={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank4_outer_incidence_bound.json'))['orbits']}
I={tuple(t[:7]):t[12].bit_length()-1 for t in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt'))}
F={i:tuple(f) for i,(f,w,d,s) in enumerate(D)}
old={int(i) for i in json.load(open('strassen_nested_quota4_nine_cap_only_rectangular_m0.json'))}
new={i for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_gauge_embeddings_m0.txt')) if c==13 and u and i not in old and sum(bool(x) for x in F[i])==5}
assert len(new)==15
E={i:tuple(e for e,v in enumerate(F[i]) if v.bit_count()>=2) for i in new};W={F[i]:i for i in new}
B=defaultdict(int)
for i,r,v,a,x,b,y,c,z in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt')):
 if i in E and r==4 and (a,b,c)==E[i]:B[i,x,y,z]|=1<<v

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
   C[i].append((need,full))
 assert len(C[i])==1920
A=defaultdict(set)
for l in open('strassen_nested_quota3_nine_d5_raw_pair_options_m0.txt'):
 tag,_,u=l.partition(' ')
 if tag=='profile':i=W.get(tuple(map(int,u.split()[:7])))
 elif i is not None:
  a,b,c,d,p,res,*g=map(int,u.split())
  if not res:A[i].add((a,b,c,d,p,*g))
assert set(A)==new
J={};C0={}
with Path('strassen_nested_quota4_nine_code13_five_leaf_m0.in').open('w') as fp:
 for i in sorted(A):
  C0[i]=(len(A[i]),0)
  for j,(a,b,c,d,p,*m) in enumerate(sorted(A[i])):
   D0=[]
   for g in product(*(bits(m[e]) for e in E[i])):
    mask=A4[F[i]]&L[i][1]&~B[i,*g]
    need={M for M,Q in C[i] if not (Q&~mask)}
    if not need:continue
    V=0
    for M in need:V|=M
    print(i,j,a,b,c,d,I[F[i]],*E[i],*F[i],*g,V,file=fp)
    D0.append((g,sorted(need)))
   J[i,j]=D0
print('new geometries',len(new),'exact anchors',sum(len(g) for g in A.values()),'tuples',sum(len(x) for x in J.values()),'viable anchors before projection',sum(bool(x) for x in J.values()))
Path('strassen_nested_quota4_nine_code13_five_leaf_m0.charts.json').write_text(json.dumps([(i,j,L) for (i,j),L in J.items()],separators=(',',':'))+'\n')
Path('strassen_nested_quota4_nine_code13_five_leaf_m0.anchors').write_text(''.join(' '.join(map(str,(i,*u)))+'\n' for i in sorted(A) for u in sorted(A[i])))
