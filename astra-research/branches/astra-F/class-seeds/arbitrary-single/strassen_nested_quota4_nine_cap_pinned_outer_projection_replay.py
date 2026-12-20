#!/usr/bin/env python3
"""Deterministic projected-input export and independent affine-flat filtering."""
from collections import defaultdict,Counter
from pathlib import Path
import sys,json
T=defaultdict(list)
for i,a,b,c,d,p,*m in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_cap_anchors_m0.txt')):T[i].append((a,b,c,d))
H=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];S=json.load(open('strassen_nested_quota4_nine_cap_plane_geometry_m0.json'))
if sys.argv[1:]==['--input']:
 for i,j,E,ell,R,L in S:
  if i<57:continue
  for g,U in L:
   V=0
   for r in U:V|=r
   print(i,j,*T[i][j],ell,*E,*H[i][0],*g,V)
 raise SystemExit
assert not sys.argv[1:]
P=Path('.')
R0={(i,j,a,b,c):(P0,Q) for i,j,a,b,c,P0,Q in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_cap_pinned_outer_projection_m0.txt'))}
D0={(i,j,a,b,c):(P0,Q) for i,j,a,b,c,P0,Q in (map(int,l.split()) for l in open('strassen_nested_quota4_nine_cap_pinned_outer_projection_dense_m0.txt'))}
assert D0 and all(R0[k]==v for k,v in D0.items())
report=[];Q=[]
for i,j,E,ell,R,L in S:
 if i<57:Q.append((i,j,E,ell,R,L));continue
 J=[]
 for g,H0 in L:
  P0,allowed=R0[i,j,*g];M=0
  for r in H0:M|=r
  assert M==P0 and allowed&~M==0
  K=[r for r in H0 if r&~allowed==0]
  if K:J.append((g,K))
 X=sorted({r for g,K in J for r in K})
 if not X:assert all((i,j,*g) in D0 for g,R in L)
 Q.append((i,j,E,ell,X,J));report.append({'case':i,'anchor':j,'gauge_all':len(L),'gauge_left':len(J),'charts_all':len(R),'charts_left':len(X)})
print('checked',len(R0),'gauge tuples, dense crosscheck',len(D0),'total survivors',sum(v['charts_left'] for v in report))
print('proved anchor exclusions:',[(v['case'],v['anchor']) for v in report if not v['charts_left']])
P.joinpath('strassen_nested_quota4_nine_cap_plane_geometry_projection_m0.json').write_text(json.dumps(Q,separators=(',',':'))+'\n')
P.joinpath('strassen_nested_quota4_nine_cap_pinned_outer_projection_cells_m0.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
