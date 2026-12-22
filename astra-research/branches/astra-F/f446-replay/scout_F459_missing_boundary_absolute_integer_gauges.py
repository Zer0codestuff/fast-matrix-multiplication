"""Near-standard physical lattice scan at the unruled P1(F2) strata."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from collections import Counter
import json,numpy as np
p=Path(__file__).parent
P=p/'verify_F450_all_half_integral_physical_gauges.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('\nout=[]')[0],str(P),'exec'),H)
V=H['vals']
W=[]
for j in ('002','102','200','201','202','222'):
 t=tuple((Q(2),Q(-1),Q(1,2))[int(x)]for x in j)
 E=V(t);C=Counter();m=0;best=-1000;good=[]
 for a,b in product(range(66),repeat=2):
  R=E[0,a,b]+E[1,b,:]+E[2,:,a]
  V0=R.min(axis=1)
  z=int(V0.max())
  if z<best:continue
  if z>best:best=z;good=[]
  for j0 in np.flatnonzero(V0==z):
   good.append((a,b,int(j0),sorted(Counter(map(int,R[j0])).items())))
 print(j,t,'best',best,'gauges',len(good),good[:4],flush=True)
 W.append(dict(state=j,representative=list(map(str,t)),best=best,representatives=good[:50],count=len(good)))
 if best>=0:break
(p/'scout_F459_missing_boundary_absolute_integer_gauges.json').write_text(json.dumps(W,indent=2)+'\n')
