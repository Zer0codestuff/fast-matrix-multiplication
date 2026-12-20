#!/usr/bin/env python3
"""All eight transverse four-word covariances must work at one heavy gauge."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import json,sys
from strassen_nested_quota4_nine_code_sat import xor,bits,echelon,reduce
P=Path('.')
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];B=D[17]['formal_image_basis'];Q=D[17]['quotient'];R=echelon(B);assert len(R)==5
F=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];E={i:tuple(e for e,u in enumerate(f[0]) if u.bit_count()>=2) for i,f in enumerate(F)}
L={int(i):int(b) for i,w,a,b in (l.split() for l in open('strassen_nested_quota4_nine_line_rank_bounds_m0.txt'))}
A4={tuple(f):m for f,n,m in json.load(open('strassen_nested_quota3_nine_d5_rank4_outer_incidence_bound.json'))['orbits']};K=defaultdict(int)
for i,r,v,a,x,b,y,c,z in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt')):
 if r==4 and (a,b,c)==E[i]:K[i,x,y,z]|=1<<v
X=[u for u in range(512) if u.bit_count()==4 and not xor(Q[j] for j in bits(u))];J=sorted(u for u in X if all(sum(u>>(1+2*j+k)&1 for k in range(2))==1 for j in range(4)))
assert len(X)==14 and len(J)==8 and all(not (u&1) for u in J)
V0=[(u,reduce(R,u)[1]) for u in X];assert all(not reduce(R,u)[0] for u in X)
T=Counter();N=Counter();U=[];kept=defaultdict(list)
s=sys.argv[1] if len(sys.argv)>1 else 'strassen_nested_quota4_nine_code17_network_gauge_maps_rectangle_even_canonical_m0.json'
for i,a,b,c,A in json.load(open(s)):
 m=A4[tuple(F[i][0])]&L[i]&~K[i,a,b,c];T[i]+=len(A);G=[]
 for z in A:
  x=[z>>(5*j)&31 for j in range(5)];v={u:xor(x[j] for j in bits(t)) for u,t in V0};assert all(v) and all(v.values())
  if any(not (m>>p&1) for p in v.values()):continue
  G.append(z)
  kept[i,a,b,c].append((z,tuple(v[u] for u in J)))
 N[i]+=len(G)
 U.append((i,a,b,c,G))
P.joinpath('strassen_nested_quota4_nine_code17_transverse_covarcuts_m0.json').write_text(json.dumps(U,separators=(',',':'))+'\n')
P.joinpath('strassen_nested_quota4_nine_code17_transverse_covarcuts_m0.words.json').write_text(json.dumps({'triangles':D[17]['weight3'],'transversals':J,'survivors':list(kept.items())},separators=(',',':'))+'\n')
print('complete ranks',dict(T),dict(N),'total',sum(T.values()),sum(N.values()))
