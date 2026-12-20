#!/usr/bin/env python3
"""Share exact projection inputs across literal anchors with identical killed-tile perturbations."""
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
import json,sys
mode=sys.argv[1];assert mode in ('code13','triangles','squares')
P=Path('.');root=f'strassen_nested_quota4_nine_{mode}_five_leaf_comp_m0'
G0=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];bits=lambda x:[i for i in range(x.bit_length()) if x>>i&1]
F0=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
F={i:tuple(f) for i,(f,w,d,s) in enumerate(G0)}
T=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];O=defaultdict(list)
for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_gauge_embeddings_m0.txt')):
 if u and sum(bool(x) for x in F[i])==5 and (c==13 if mode=='code13' else 1<=c<=9 if mode=='triangles' else c in (11,12)):
  O[i].append((c,sum(bool(z&1) for z in T[c]['weight3']) if mode!='squares' else (3 if c==11 else 4)))
assert len(O)==15
E={i:tuple(e for e,v in enumerate(F[i]) if v.bit_count()>=2) for i in O}
L={int(i):(int(a),int(b)) for i,w,a,b in (l.split() for l in open('strassen_nested_quota4_nine_line_rank_bounds_m0.txt'))}
A3={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank3_outer_incidence_bound.json'))['orbits']};A4={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank4_outer_incidence_bound.json'))['orbits']}
I={tuple(t[:7]):t[12].bit_length()-1 for t in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt'))}
B=[defaultdict(int),defaultdict(int)]
for i,r,v,a,x,b,y,c,z in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt')):
 if i in E and (a,b,c)==E[i]:B[r-3][i,x,y,z]|=1<<v

def sp(v):
 S={0}
 for x in v:S|={y^x for y in S}
 return frozenset(S)
V=[s for s in {sp(v) for v in combinations(range(1,32),3)} if len(s)==8];assert len(V)==155
C=defaultdict(list)
if mode=='code13':
 for i in E:
  ell=I[F[i]];assert 0<ell<32
  for S in V:
   if ell in S:continue
   off=sum(1<<u for u in S if u)
   for v in range(1,32):
    if v in S or (ell^v) in S:continue
    need=sum(1<<(v^u) for u in S if u)
    full=off|need|sum(1<<(v^ell^u) for u in S if u)
    C[i].append((need,full))
  assert len(C[i])==1920

@lru_cache(None)
def chart(i,g):
 r3=A3[F[i]]&L[i][0]&~B[0][i,*g];r4=A4[F[i]]&L[i][1]&~B[1][i,*g]
 ell=I[F[i]]
 if mode=='triangles':
  s=sum(1<<p for p in bits(r3) if r3>>(p^ell)&1)
  return s,r4
 if mode=='squares':
  s=sum(1<<p for p in bits(r4) if r4>>(p^ell)&1)
  return s,(r3,r4)
 T=sorted({h for h,r in C[i] if not(r&~r4)});s=0
 for h in T:s|=h
 return s,T

@lru_cache(None)
def ct(a,c):return sum(((c&(a>>(4*j)&15)).bit_count()%2)<<j for j in range(4))
def p0(a,b):return sum((((x&a).bit_count()*(y&b).bit_count())&1)<<e for e,(x,y,z) in enumerate(F0))
def mat(a,b):return sum(b<<(4*j) for j in bits(a))
A=defaultdict(list)
for i,a,b,c,d,p,*m in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_five_leaf_anchors_m0.txt')):A[i].append((a,b,c,d,p,*m))
REPS=[tuple(map(int,l.split())) for l in open('strassen_nested_quota4_nine_five_leaf_anchor_reps_m0.in')]
U={i:[(x,y) for x,y in product(range(1,16),repeat=2) if not(p0(x,y)&~sum(1<<e for e in E[i]))] for i in E}
assert all(U[i] for i in E)
J={};Q={};X=[];NY=0
with P.joinpath(root+'.in').open('w') as fout:
 for i,j in REPS:
  a,b,c,d,p,*m=A[i][j];sig=tuple(mat(ct(a,x),ct(b,y)) for x,y in U[i]);fi=J.setdefault((i,sig),j);gg=[]
  for g in product(*(bits(m[e]) for e in E[i])):
   M,T=chart(i,g)
   if not M:continue
   gg.append(g)
   if (i,fi,g) in Q:continue
   Q[i,fi,g]=(M,T);print(i,fi,a,b,c,d,I[F[i]],*E[i],*F[i],*g,M,file=fout)
  X.append((i,j,fi,gg));NY+=len(gg)
print(mode,'representatives',len(REPS),'signatures',len(J),'total gauge visits',NY,'unique exact projections',len(Q),flush=True)
P.joinpath(root+'.chart_index.json').write_text(json.dumps([(i,j,g,M) for (i,j,g),(M,T) in Q.items()],separators=(',',':'))+'\n')
charts={(i,g):T for (i,j,g),(M,T) in Q.items()}
P.joinpath(root+'.chart_values.json').write_text(json.dumps([(i,g,T) for (i,g),T in charts.items()],separators=(',',':'))+'\n')
P.joinpath(root+'.map.json').write_text(json.dumps(X,separators=(',',':'))+'\n')
P.joinpath(root+'.codes.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
