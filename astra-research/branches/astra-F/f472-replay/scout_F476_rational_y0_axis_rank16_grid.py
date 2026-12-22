"""Generate exact normalized rank-two tape samples for the y0-only slice."""
from pathlib import Path
from fractions import Fraction as Q
import json
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
V=[]
for u in range(-9,10):
 t=(Q(-1),Q(-1+2*H['p0']*u))+tuple(Q(-1)for _ in range(4))
 J,S=H['hit'](t)
 print(u,J,flush=True)
 if S:V.append(dict(u=u,t=t,slots=S))
 assert S is not None
(p/'scout_F476_rational_y0_axis_rank16_grid.json').write_text(json.dumps(V,default=str,separators=(',',':'))+'\n')
