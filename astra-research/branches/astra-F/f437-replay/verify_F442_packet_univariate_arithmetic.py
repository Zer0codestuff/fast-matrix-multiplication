"""Reconstruct local parameter and certify exact functions, 2-adic lifts, and finite integer tests."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import prod
from collections import Counter
import json
from sympy import Poly,Symbol,rational_interpolate,cancel,fraction,resultant,ZZ,Rational
from flint import fmpq_poly, fmpq
p=Path(__file__).parent
P='verify_F441_binary_five_'
D0=json.loads((p/(P+'packet_census.json')).read_text())
D=json.loads((p/'scout_F442_packet_univariate_hensel.json').read_text())
x=Symbol('x')
def toQ(u):return fmpq(int(u.p),int(u.q))
def pull(f):return fmpq_poly([toQ(u)for u in reversed(Poly(f,x).all_coeffs())])
def norm(n,d):
 g=n.gcd(d);n=n//g;d=d//g
 c=d.leading_coefficient();return (n/c,d/c)
def add(a,b):return norm(a[0]*b[1]+a[1]*b[0],a[1]*b[1])
def mul(a,b):return norm(a[0]*b[0],a[1]*b[1])
Y=[]
for d,d0 in zip(D,D0):
 assert d['helpers']==d0['helpers'];ds=d0['dims']
 o=d['even_offset'];idx=d['k'];ss=d['samples']
 data=[((t-o)//2,[Rational(v)for v in V])for t,V in ss]
 diag=[]
 for j in range(len(d['vars'])):
  pts=[(t,V[j])for t,V in data]
  ans=None
  for s in range(min(25,len(pts)-1)):
   for n in range(s+1):
    try:
     f=cancel(rational_interpolate(pts[:s+1],n,X=x))
     a,b=map(lambda z:Poly(z,x),fraction(f))
     if a.degree()>n or b.degree()>s-n:continue
     if all(b.eval(t)!=0 and a.eval(t)==u*b.eval(t)for t,u in pts):
      ans=(a,b);break
    except (ValueError,TypeError,ZeroDivisionError):pass
   if ans is not None:break
  assert ans is not None
  diag.append(ans)
 assert (diag[idx][0]-Poly(o+2*x,x)*diag[idx][1]).is_zero
 S=[[[(pull(1),pull(1))]*q for q in ds]for j in range(5)]
 for (j,a,i),(n,q) in zip(d['vars'],diag):S[j][a][i]=norm(pull(n.as_expr()),pull(q.as_expr()))
 for z,w in zip(product(*(range(n)for n in ds)),d0['projected']):
  u=(pull(0),pull(1))
  for s in S:u=add(u,mul(mul(s[0][z[0]],s[1][z[1]]),s[2][z[2]]))
  assert u==(pull(w),pull(1))
 # A and B pivots are one. Require their parity and C parity on every Z_2 input,
 # after clearing rational coefficient denominators jointly in each fraction.
 pdata=[]
 for (n,q) in diag:
  den,pn=q.clear_denoms(convert=True);num,nn=n.clear_denoms(convert=True)
  from math import lcm,gcd
  L=lcm(int(den),int(num));A=nn.mul_ground(L//int(num));B=pn.mul_ground(L//int(den))
  g=gcd(int(A.content()),int(B.content()));A=A.exquo_ground(g);B=B.exquo_ground(g)
  pdata.append((A,B))
 print('helpers',d['helpers'],'profile',Counter((a.degree(),b.degree())for a,b in pdata),flush=True)
 V=[]
 for j,(a,b) in enumerate(pdata):
  vv=Rational(d['source'][j]);want=int(vv.p)*pow(int(vv.q),-1,2)%2
  va=[(int(a.eval(t))%2,int(b.eval(t))%2,want)for t in range(2)]
  assert all(k==(want,1,want)for k in va),(j,va,a.as_expr(),b.as_expr())
  V.append(va)
 Z=[]
 for z,(i,a,j) in enumerate(d['vars']):
  if a!=2:continue
  A,B=pdata[z]
  if B.degree()<=0:continue
  r=abs(int(resultant(A,B)));assert r>0
  Z.append((r,z,A,B))
 print('integer-output candidates by resultant',[(r,z,str(A.as_expr()),str(B.as_expr()))for r,z,A,B in sorted(Z,key=lambda t:t[:2])[:10]],flush=True)
 Y.append(dict(helpers=d['helpers'],vars=d['vars'],offset=o,gauge=idx,profile=[(str(A.as_expr()),str(B.as_expr()))for A,B in pdata],parity=V,resultants=[(r,z)for r,z,_,_ in Z]))
(p/'verify_F442_packet_univariate_arithmetic.json').write_text(json.dumps(Y,indent=2)+'\n')
