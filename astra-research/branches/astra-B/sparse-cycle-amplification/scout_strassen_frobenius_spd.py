#!/usr/bin/env python3
"""Local numerical (not proof) scout of all real SPD Strassen gauges."""
import numpy as np
import json, math
from pathlib import Path
r=Path(__file__).parent
p=(r/'replay_masked_bilinear_growth_tradeoff.py').read_text();g={'__file__':str(r/'replay_masked_bilinear_growth_tradeoff.py')}
exec(p[:p.index('sl,su=growth(D)')],g)
U0=np.array(g['A']).reshape(7,2,2);V0=np.array(g['B']).reshape(7,2,2).transpose(0,2,1);W0=np.array(g['C']).reshape(7,2,2)

def sp(x):
 a,b=x;t=np.hypot(a,b)
 return np.cosh(t)*np.eye(2)+(np.sinh(t)/t if t else 1.)*np.array([[a,b],[b,-a]])
def arrays(x):
 P,Q,R=(sp(q) for q in x.reshape((3,2)))
 U=np.linalg.inv(P).T@U0@Q.T;V=np.linalg.inv(Q).T@V0@R.T;W=P@W0@np.linalg.inv(R)
 return U,V,W
def F(x):
 U,V,W=arrays(x);return sum(np.linalg.norm(U,axis=(1,2))*np.linalg.norm(V,axis=(1,2))*np.linalg.norm(W,axis=(1,2)))
def grad(x,h=1e-6):
 return np.array([(F(x+h*e)-F(x-h*e))/(2*h) for e in np.eye(6)])
x=np.zeros(6);H=np.eye(6)
for i in range(75):
 g=grad(x);v=-H@g
 if np.linalg.norm(g)<1e-8:break
 t=1
 while F(x+t*v)>F(x)+1e-4*t*g@v:
  t*=.5
  if t<1e-12:break
 s=t*v;xn=x+s;y=grad(xn)-g
 if s@y>1e-20:
  rho=1/(s@y);T=np.eye(6)-rho*np.outer(s,y);H=T@H@T.T+rho*np.outer(s,s)
 x=xn
U,V,W=arrays(x);triples=[tuple(np.linalg.norm(M,axis=(1,2))) for M in (U,V,W)]
res={'standard':F(np.zeros(6)), 'best':F(x), 'tangent':x.tolist(), 'grad_norm':float(np.linalg.norm(grad(x))), 'spd':[sp(v).tolist() for v in x.reshape(3,2)], 'atom_growth':(np.array(triples[0])*triples[1]*triples[2]).tolist()}
print(res)
(r/'STRASSEN-EUCLIDEAN-SPD-SCOUT.json').write_text(json.dumps(res,indent=2)+'\n')
