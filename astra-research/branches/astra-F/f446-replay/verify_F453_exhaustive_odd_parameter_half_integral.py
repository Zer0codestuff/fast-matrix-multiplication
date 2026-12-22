"""Finite admissibility calculation for all depth-one gauges on the odd scalar chart."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,numpy as np
p=Path(__file__).parent
P=p/'verify_F450_all_half_integral_physical_gauges.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('\nout=[]')[0],str(P),'exec'),H)
V=H['vals']
W=[]
for t in product((3,5),(1,-1),(3,5)):
 E=V(t);C=Counter();m=0;extN=0;core_best=-1000;good=[]
 for a,b in product(range(66),repeat=2):
  R=E[0,a,b]+E[1,b,:]+E[2,:,a]
  V0=R[:,:32].min(axis=1);V1=R[:,32:].min(axis=1)
  I=np.flatnonzero(V0>=-1)
  extN+=len(I)
  if len(I):core_best=max(core_best,int(V1[I].max()))
  for j in I:
   if V1[j]>=-1:good.append((a,b,int(j)))
 h=sum((abs(x-1)&-abs(x-1)).bit_length()-1 for x in t[::2])
 print(t,'native depth',h,'exterior-allowed triples',extN,'core best',core_best,'admitted',good,flush=True)
 W.append(dict(representative=t,native_depth=h,exterior_allowed=extN,core_best_val=core_best,gauge_indices=good))
(p/'verify_F453_exhaustive_odd_parameter_half_integral.json').write_text(json.dumps(W,indent=2)+'\n')
