"""Exact ambient integer reconstruction from a five-product packet specialization."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import gcd,lcm,prod
import json
from flint import fmpq as F, fmpq_mat as M
from sympy import var,sympify,Rational
p=Path(__file__).parent
x=var('x')
A=json.loads((p.parent/'f435-replay/scout_F436_actual_D1069_integer_lifts.json').read_text())[0]
R=[[[Q(v)for v in t]for t in s]for s in A['ambient']]
d0=json.loads((p/'verify_F441_binary_five_packet_census.json').read_text())[0]
d=json.loads((p/'verify_F442_packet_univariate_arithmetic.json').read_text())[0]
ds=d0['dims'];J=d0['current_slots'];proj=d0['projection'];assert d0['helpers']==d['helpers']==[1,7]
def f(v):return F(v.numerator,v.denominator)
def q(v):return Q(int(v.numerator),int(v.denominator))
def atom(s,z):return prod(s[a][z[a]]for a in range(3))
def primitive(s):
 T=[];c=Q(1)
 for a in s:
  L=lcm(*(x.denominator for x in a))
  Z=[int(v*L)for v in a];g=gcd(*Z);assert g
  T.append([v//g for v in Z]);c*=Q(g,L)
 if c.denominator!=1:return None
 T[2]=[v*c.numerator for v in T[2]];return T
U=[]
for a,k in enumerate(ds):
 S=[];B=[]
 for j in J:
  G=[f(R[j][a][z])for z in proj[a]]
  if M(S+[G]).rank()>len(S):S.append(G);B.append([f(v)for v in R[j][a]])
 assert len(S)==k
 L=M(B).transpose()*M(S).transpose().inv()
 assert [[L[z,w]for w in range(k)]for z in proj[a]]==[[F(i==j)for j in range(k)]for i in range(k)]
 for j in J:assert (L*M([[f(R[j][a][z])]for z in proj[a]])).entries()==[f(v)for v in R[j][a]]
 U.append(L)
V=list(product(range(16),repeat=3))
P=[sum(atom(R[j],z)for j in J)for z in V]
T=[sum(atom(s,z)for s in R)for z in V]
res=[]
for u in (-2,-1,0,1):
 S=[[[Q(1)]*k for k in ds]for j in range(5)]
 for (j,a,i),(p0,p1) in zip(d['vars'],d['profile']):
  v=sympify(p0).subs(x,u)/sympify(p1).subs(x,u)
  S[j][a][i]=Q(int(v.p),int(v.q))
 W=[[[q(v)for v in (U[a]*M([[f(g)]for g in s[a]])).entries()]for a in range(3)]for s in S]
 assert [sum(atom(s,z)for s in W)for z in V]==P
 I=[primitive(s)for s in W]
 bad=[j for j,s in enumerate(I)if s is None]
 print('parameter',u,'projected noninteger',sum(primitive(s)is None for s in S),'ambient noninteger',bad,flush=True)
 if bad:
  res.append(dict(u=u,bad_slots=bad));continue
 full=[primitive(R[j])for j in range(17)if j not in J]+I
 assert len(full)==17 and all(full) and all(all(any(v for v in a)for a in t)for t in full)
 assert [sum(atom(s,z)for s in full)for z in V]==T
 assert all(isinstance(v,int)for s in full for a in s for v in a)
 res.append(dict(u=u,integer_core_factors=full,max_coefficient=max(abs(v)for s in full for a in s for v in a),native_4096_checksum=sum((i+1)*v for i,v in enumerate(T))))
(p/'verify_F442_actual_D1069_integer17.json').write_text(json.dumps(res,indent=2,default=str)+'\n')
