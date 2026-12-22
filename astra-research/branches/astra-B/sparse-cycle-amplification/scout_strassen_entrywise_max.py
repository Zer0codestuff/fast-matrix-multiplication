#!/usr/bin/env python3
"""Finite exploratory scout; do not treat any value as a lower bound."""
import numpy as np
import math, json, random
from pathlib import Path
rt=Path(__file__).parent
p=(rt/'scout_strassen_frobenius_spd.py').read_text();g={'__file__':str(rt/'scout_strassen_frobenius_spd.py')}
exec(p[:p.index('x=np.zeros(6)')],g)
U0,V0,W0=(g[a] for a in ('U0','V0','W0'));r=random.Random(301376)
def inv(a):return np.array([[a[1,1],-a[0,1]],[-a[1,0],a[0,0]]]) # det1

def mat(theta,a,b):
 c,s=math.cos(theta),math.sin(theta);return np.array([[c,-s],[s,c]])@np.array([[math.exp(a),b],[0,math.exp(-a)]])
def out(x):
 P,Q,R=[mat(*v) for v in x.reshape((3,3))];U=inv(P).T@U0@Q.T;V=inv(Q).T@V0@R.T;W=P@W0@inv(R)
 return (abs(W)*((abs(U).sum(axis=(1,2))*abs(V).sum(axis=(1,2)))[:,None,None])).sum(axis=0)
def f(x):return float(out(x).max())

def nelder(x,step=.5,loops=900):
 d=len(x);points=np.vstack((x,x+step*np.eye(d)));vals=[f(v) for v in points]
 for k in range(loops):
  ii=np.argsort(vals);points=points[ii];vals=[vals[i] for i in ii];cent=points[:-1].mean(axis=0);q=2*cent-points[-1];oq=f(q)
  if oq<vals[0]:
   z=3*cent-2*points[-1];oz=f(z);points[-1]=z if oz<oq else q;vals[-1]=min(oz,oq)
  elif oq<vals[-2]:points[-1]=q;vals[-1]=oq
  else:
   z=(cent+(q if oq<vals[-1] else points[-1]))/2;oz=f(z)
   if oz<min(oq,vals[-1]):points[-1]=z;vals[-1]=oz
   else:
    for i in range(1,d+1):points[i]=(points[i]+points[0])/2;vals[i]=f(points[i])
  if max(vals)-min(vals)<1e-10:break
 ii=np.argmin(vals);return vals[ii],points[ii]

best=(12.,np.zeros(9));outcomes=[]
for j in range(190):
 x=np.array([r.gauss(0,.15 if j<35 else .75) for i in range(9)]) if j else np.zeros(9)
 o,p=nelder(x)
 outcomes.append(o)
 if o<best[0]:
  best=o,p;print('best',o,out(p),p,flush=True)
res={'standard':out(np.zeros(9)).tolist(),'best':best[0], 'G':out(best[1]).tolist(),'gauge':best[1].tolist(),'outcomes_sorted':sorted(outcomes)[:20]}
(rt/'STRASSEN-ENTRYWISE-MAX-SCOUT.json').write_text(json.dumps(res,indent=2)+'\n');print(res)
