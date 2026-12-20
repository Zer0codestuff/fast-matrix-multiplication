#!/usr/bin/env python3
import json
from pathlib import Path
T='strassen_nested_quota4_nine_cap_pinned_outer_projection_tiled'
a=Path(T+'_m0.txt');b=Path(T+'_dense_m0.txt');assert a.read_bytes()==b.read_bytes()
D={(i,j,x,y,z):(M,N) for i,j,x,y,z,M,N in (map(int,l.split()) for l in a.open())};assert len(D)==816
Q=json.load(open('strassen_nested_quota4_nine_cap_plane_geometry_m0.json'));R=[];used=set();T0=0
for i,j,E,ell,R0,L in Q:
 if i<57:continue
 for g,U in L:
  K=(i,j,*g);assert K not in used;used.add(K);M,N=D[K];acc=0
  for r in U:acc|=r
  assert acc==M and not(N&~M)
  assert all(r&~N for r in U),(i,j,g)
 T0+=len(R0);R.append((i,j,len(L),len(R0)))
assert set(D)==used and len(R)==14 and T0==8064
print('all 14 final pinned anchors excluded; all 816 gauge masks independently reproduced; zero remaining charts')
Path('strassen_nested_quota4_nine_cap_pinned_outer_projection_tiled_cells_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
