#!/usr/bin/env python3
"""Rational arc D1173: direct lost terms and finite coefficient-root census."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from hashlib import sha256
import json
import numpy as np
from sympy import Poly,QQ,symbols
from verify_D873_DPS48_full_tangent import mod
x=Path('verify-D1173-DPS48-original-24-leaf-mixed-arc.json')
Y=json.loads(x.read_text());W=Y['changed_products']
D=json.loads(Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json').read_text())
m=np.array(Y['leg_integer_scales'],np.int64)
J=np.array(D['term_factors'],np.int64)
J0=np.zeros((4,3,336,64),np.int64)
J0[0]=J.transpose(1,0,2)*m[:,None,None]
J0[:, :, W, :]=np.array(Y['changed_abc_samples'],np.int64).transpose(1,2,0,3)
z=symbols('t')
# Per-factor primitive numerator vector. Work with integer coefficients up to a common scalar.
Jp=[];G=[]
for a in range(3):
 PP=[];GG=[]
 for h in range(336):
    if h not in W:
       N=J0[0,a,h];p=[Poly(int(w),z,domain=QQ)for w in N];g=Poly(1,z,domain=QQ)
    else:
       p=[Poly.from_list([int(q)for q in row[::-1]],z,domain=QQ)for row in J0[:,a,h].T]
       g=next(t for t in p if t)
       for u in p:g=g.gcd(u)
    g=g.monic();GG.append(g)
    PP.append([u.exquo(g)for u in p])
 Jp.append(PP);G.append(GG)
for a in range(3):
    q={}
    for h in W:
       f=G[a][h]
       if f.degree()>0:q[str(f.as_expr())]=q.get(str(f.as_expr()),[])+[h]
    print('mode',a,'whole-factor zeros',[(k,len(v))for k,v in q.items()],flush=True)
B=[]
for a in range(3):
 for h in W:
    for f,k in G[a][h].factor_list()[1]:
       if f.degree()==1:B.append(-Fraction(str(f.nth(0)))/Fraction(str(f.nth(1))))
S=sorted(set(B+[Fraction(x,y)for x in range(-9,10)for y in range(1,7)if 2*x*x+y*y<=200]))
def rats(l,f):
 return [Fraction(str(x.eval(f)))for x in l]
D0=[]
for q in S:
   phi=1-q+q*q
   if not phi:continue
   polls=[]
   for a in range(3):
      poles=[];zeros=[];peers={}
      for h in range(336):
         if not G[a][h].eval(q):zeros.append(h);continue
         U=rats(Jp[a][h],q)
         k=next((x for x in U if x),None)
         assert k is not None
         u=tuple(x/k for x in U)
         peers.setdefault(u,[]).append(h)
      hits=[h for h in peers.values()if len(h)>1]
      polls.append([zeros,hits])
   if any(z or k for z,k in polls):
      print(q,polls,flush=True)
      D0.append([str(q),polls])
s=json.dumps(dict(count=len(S),source_sha=sha256(x.read_bytes()).hexdigest(),rational_samples=D0,
   whole_factor_gcds=[[h,a,str(G[a][h].as_expr())]for h in W for a in range(3)if G[a][h].degree()>0]),indent=2)+'\n'
Path('scout-D1175-DPS48-original-24-arc-direct-specializations.json').write_text(s)
print(sha256(s.encode()).hexdigest())
