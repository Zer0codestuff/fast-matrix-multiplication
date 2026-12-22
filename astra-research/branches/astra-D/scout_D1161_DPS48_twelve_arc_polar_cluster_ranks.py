#!/usr/bin/env python3
"""Polar-cluster finite parts, exact residue vectors and modular flattening lower bounds."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Gq
from hashlib import sha256
import json
import numpy as np
from sympy import QQ,Poly,symbols
from verify_D873_DPS48_full_tangent import mod
p=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json')
D=json.loads(p.read_text());W=D['W']
y,z=symbols('y z');F=QQ.alg_field_from_poly(Poly(z*z-z+1,z))
cv=lambda a,b:F.convert(Gq(a))+F.convert(Gq(b))*F.unit
pp=lambda t:Poly.from_list([cv(*v)for v in t[::-1]],y,domain=F)
one=Poly(1,y,domain=F)
P=65521;z0=next(i for i in range(P)if (i*i-i+1)%P==0)
def pell(x):
  d=[Gq(str(t))for t in x.to_list()]
  if len(d)==2:d=[d[1],d[0]]
  elif len(d)==1:d=d+[Gq(0)]
  else:return 0
  return sum(q.numerator*pow(q.denominator,-1,P)*k for q,k in zip(d,[1,z0]))%P
T=[]
for s in D['factors']:
    d=pp(s['den']);U=[pp(t)for t in s['num']]
    g=next(t for t in U if t)
    for t in U:g=g.gcd(t)
    T.append((d,g,[t.exquo(g)for t in U]))
def at(v,b):
    if b is None:return v.rep.LC()
    return v.rep.eval(b)
def dz(v,f): 
    k=0
    while True:
       w,r=v.div(f)
       if r:return k,v
       k+=1;v=w
def finite(t,b):
 C=[];s=F.one;vs=0
 for d,g,A in t:
    if b is None:
       M=max(int(u.degree())for u in A if u);j=0;g0=g;d0=d
       B=[u.rep.LC()if u and int(u.degree())==M else F.zero for u in A]
       vs+=int(d.degree()-g.degree()-M)
    else:
       f=Poly.from_list([F.one,-b],y,domain=F)
       j,g0=dz(g,f);k,d0=dz(d,f);vs+=j-k
       B=[at(u,b)for u in A]
    s*=at(g0,b)/at(d0,b);C.append(B)
 if vs<0:return vs,None
 if vs>0:return vs,[[F.zero]*16]*3
 C[0]=[x*s for x in C[0]]
 return vs,C
def ten(C):
 v=np.array([[pell(x)for x in r]for r in C],np.int64)
 return np.einsum('i,j,k->ijk',*v)%P
OO=sum(ten(finite(T[3*j:3*j+3],F.zero)[1])for j in range(12))%P
Z=[]
for v in [None,-F.one,-F.unit/F.convert(2),F.one-F.unit]:
 C=[finite(T[3*j:3*j+3],v)for j in range(12)]
 X=(OO-sum(ten(m)for nu,m in C if nu>=0))%P
 R=[mod(np.moveaxis(X,a,0).reshape(16,256),P).rank()for a in range(3)]
 print('pole',v,'count',sum(k<0 for k,_ in C),'ranks',R,flush=True)
 Z.append(dict(pole=None if v is None else list(map(str,v.to_list())),vals=[k for k,_ in C],ranks=R,
               support=int(np.count_nonzero(X))))
s=json.dumps(Z,indent=2)+'\n';Path('scout-D1161-DPS48-twelve-arc-polar-cluster-ranks.json').write_text(s)
print(sha256(s.encode()).hexdigest())
