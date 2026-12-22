"""Alternative single-free-coordinate sections, including square-root-friendly sixth perturbations."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json
import numpy as np
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0].replace('u=np.array([mod(((BQ[i]if free is None else free[i])-Y[i])/m)for i in FF],dtype=np.int64)','u=np.zeros(len(FF),dtype=np.int64) if force is not None else np.array([mod(((BQ[i]if free is None else free[i])-Y[i])/m)for i in FF],dtype=np.int64)'),str(P),'exec'),H)
p0=H['p0'];I=[int(j)for j in np.flatnonzero(H['DT'])]
J=H['J'];W=H['BQ']
print('tangent support',len(I), 'zero free gauges',sum(not W[j]for j in I),flush=True)
I.sort(key=lambda i:(bool(W[i]),abs(W[i]),i))
N=int(sys.argv[3])if len(sys.argv)>3 else 40
Z=[]
for y in [Q(-1+2*p0),-Q(1+p0)**2,-Q(1,1+p0)**2,Q(-1-2*p0)]:
 t=(-Q(1),-Q(1),-Q(1),y,-Q(1),-Q(1))
 for c,i in enumerate(I[:N]):
  z,S=H['hit'](t,force=(i,W[i]))
  if z['status']=='exact rational':
   print('success',y,i,z,flush=True)
   Z.append(dict(y=y,gauge=i,slots=S,status=z))
   break
  if c%10==0:print(y,c,i,z,flush=True)
 else:Z.append(dict(y=y,attempted=N,success=False))
(p/f'scout_F478_rank16_sixth_axis_sections_p{p0}.json').write_text(json.dumps(Z,default=str,separators=(',',':'))+'\n')
