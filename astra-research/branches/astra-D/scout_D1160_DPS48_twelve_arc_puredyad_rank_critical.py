#!/usr/bin/env python3
"""Check all regular arc points for an opposite-dyad dependency allowing outside pure gauges."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from fractions import Fraction as Gq
from hashlib import sha256
import json
import numpy as np
from sympy import QQ,Poly,symbols
from sympy.polys.matrices import DomainMatrix
from verify_D873_DPS48_full_tangent import mod
pre=Path('scout_D1133_DPS48_split_tenth_packet_tangent.py').read_text()
exec(pre[:pre.index('D=json.loads')])
p=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json')
D=json.loads(p.read_text());W=D['W'];O=[h for h in range(48)if h not in W]
z,y=symbols('z y');F=QQ.alg_field_from_poly(Poly(z*z-z+1,z));FY=F.poly_ring(y)
one=lambda x:F.convert(Gq(x[0]))+F.convert(Gq(x[1]))*F.unit
ev=lambda x:x.to_list()
P=65521;z0=next(i for i in range(P)if (i*i-i+1)%P==0)
def pell(x):
  d=[Gq(str(t))for t in x.to_list()]
  if len(d)==2:d=[d[1],d[0]]
  elif len(d)==1:d=d+[Gq(0)]
  else:return 0
  return sum(q.numerator*pow(q.denominator,-1,P)*k for q,k in zip(d,[1,z0]))%P
def mat(X,H=F):
   return DomainMatrix(X,(len(X),len(X[0])),H)
def typ(X):
   return FY.from_sympy(X.as_expr())
def prim(R):
   k=next(x for x in R if x)
   for q in R:k=k.gcd(q)
   return [typ(q.exquo(k))for q in R]
R=[prim([Poly.from_list([one(c)for c in t[::-1]],y,domain=F)for t in s['num']])for s in D['factors']]
def val0(q):return q.get((0,),F.zero)
X0=[];Ra=Random(4581046)
for a,b in combinations(range(3),2):
   Ha=[[one(V[a][h][0][i])*one(V[b][h][0][j])for h in O]for i,j in product(range(16),repeat=2)]
   Ha0=np.array([[pell(c)for c in t]for t in Ha],np.int64)
   L,r=mod(Ha0.T,P).rref();assert r==36
   fp=[next(i for i in range(256)if L[j,i])for j in range(36)]
   IX=[i for i in range(256)if i not in fp]
   Q=mat([Ha[i]for i in fp]).inv()
   L=mat([Ha[i]for i in IX]).matmul(Q).to_list()
   HH=[[R[3*h+a][i]*R[3*h+b][j]for h in range(12)]for i,j in product(range(16),repeat=2)]
   J=[]
   for s,i in enumerate(IX):
       u=[]
       for j in range(12):u.append(HH[i][j]-sum((HH[k][j]*l for k,l in zip(fp,L[s])if l),FY.zero))
       J.append(u)
   A0=np.array([[pell(val0(w)) for w in q]for q in J],np.int64)
   G=None;C=[]
   for w in range(10):
       order=list(range(220))
       if w:Ra.shuffle(order)
       E,r=mod(A0[order].T,P).rref();assert r==12
       jx=[order[next(i for i in range(220)if E[z,i])]for z in range(12)]
       Q=mat([J[i]for i in jx],FY).det();assert Q
       U=Poly(FY.to_sympy(Q),y,domain=F)
       G=U.monic() if G is None else G.gcd(U).monic()
       C.append((jx,int(U.degree()),str(G.as_expr())))
       print(a,b,w,'det degree',U.degree(),'gcd',G.as_expr(),flush=True)
       if G.degree()==0:break
   X0.append(dict(modes=(a,b),trials=C,final_gcd=str(G.as_expr()),factorization=[(str(x.as_expr()),m)for x,m in G.factor_list()[1]]))
s=json.dumps(X0,indent=2)+'\n';Path('scout-D1160-DPS48-twelve-arc-puredyad-rank-critical.json').write_text(s)
print(sha256(s.encode()).hexdigest())
