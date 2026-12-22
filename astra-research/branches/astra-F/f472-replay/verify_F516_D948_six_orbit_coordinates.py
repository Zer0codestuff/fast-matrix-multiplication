"""Recover all six marked palette coordinates as exact physical pair-trace invariants."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
p=Path(__file__).parent
P=p/'verify_F482_D887_exact_D956_gauge.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('styles=')[0],str(P),'exec'),H)
u,v=H['uv'];F=H['F'];x=F(u);y=F(v)
J=[[(2,7),(6,13)],[(1,29),(5,11)],[(1,27),(0,30)]]
S=[]
for a,T in enumerate(H['T']):
 P0=[]
 for s in T['slot_projectors']:
  d=H['pt'](s['trace_denominator'],x,y)
  P0.append([H['pt'](w,x,y)/d for w in s['outer_numerator']])
 V=[]
 for (j,k),w in zip(J[a],(x,y)):
  r=sum(P0[j][4*i+l]*P0[k][4*l+i]for i,l in product(range(4),repeat=2))
  assert r==w
  V.append((j,k,r.str()))
 S.append(dict(a=a,recovered=V))
out=p/'verify_F516_D948_six_orbit_coordinates.json'
out.write_text(json.dumps(S,indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest())
