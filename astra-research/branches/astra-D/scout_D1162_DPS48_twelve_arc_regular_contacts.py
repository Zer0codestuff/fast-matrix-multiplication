#!/usr/bin/env python3
"""All regular within-arc and arbitrary outside-native same-leg contact points."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from fractions import Fraction as Gq
from hashlib import sha256
import json
from sympy import QQ,Poly,symbols
pre=Path('scout_D1133_DPS48_split_tenth_packet_tangent.py').read_text()
exec(pre[:pre.index('D=json.loads')])
p=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json')
D=json.loads(p.read_text());W=D['W'];O=[h for h in range(48)if h not in W]
z,y=symbols('z y');F=QQ.alg_field_from_poly(Poly(z*z-z+1,z))
cv=lambda a,b:F.convert(Gq(a))+F.convert(Gq(b))*F.unit
pp=lambda t:Poly.from_list([cv(*v)for v in t[::-1]],y,domain=F)
linear=lambda a:Poly.from_list([F.one,-a],y,domain=F)
unit=Poly(1,y,domain=F)
def prim(R):
   k=next(x for x in R if x)
   for q in R:k=k.gcd(q)
   return [q.exquo(k)for q in R]
T=[prim([pp(t)for t in s['num']])for s in D['factors']]
def proj(X,Y):
  i=next(i for i,v in enumerate(X)if v)
  J=Poly(0,y,domain=F)
  for j in range(16):
     u=X[i]*Y[j]-X[j]*Y[i]
     J=J.gcd(u)
     if J.degree()==0:return J
  for i,j in combinations(range(16),2):
     J=J.gcd(X[i]*Y[j]-X[j]*Y[i])
     if J.degree()==0:return J
  assert J # two different ambient leaves are never the same at y=0
  return J.monic()
B=(linear(-F.one)*linear(-F.unit/F.convert(2))*linear(F.one-F.unit)).monic()
Z=[];H=[]
for a in range(3):
  for h,k in combinations(range(12),2):
     U=proj(T[3*h+a],T[3*k+a]);C=U
     while U.gcd(B).degree()>0:U=U.exquo(U.gcd(B))
     if C.degree()>0:Z.append(dict(role=a,src=W[h],arc_peer=W[k],all=str(C.as_expr()),regular=str(U.as_expr())))
  for h,k in product(range(12),range(48)):
     if W[h]==k:continue
     Y=[pp([s])for s in V[a][k][0]]
     U=proj(T[3*h+a],Y);C=U
     while U.gcd(B).degree()>0:U=U.exquo(U.gcd(B))
     if C.degree()>0:Z.append(dict(role=a,src=W[h],native_peer=k,all=str(C.as_expr()),regular=str(U.as_expr())))
  print(a,'contacts',len(Z),'regular',sum(z['regular']!='1'for z in Z),flush=True)
for k in Z:
 if k['regular']!='1':print(k)
s=json.dumps(Z,indent=2)+'\n';Path('scout-D1162-DPS48-twelve-arc-regular-contacts.json').write_text(s)
print(sha256(s.encode()).hexdigest())
