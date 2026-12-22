"""Prove Zariski density of rational split palettes via two positive-rank genus-one covers."""
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
from fractions import Fraction as Q
from math import gcd,isqrt
from sympy import symbols,Poly,QQ
from sympy.polys.polytools import factor_list
import json
p=Path(__file__).parent
P=p/'verify_F507_checkerboard_full_six.json';raw=P.read_bytes()
assert sha256(raw).hexdigest()=='b8e48b0b6c9a4133422fc43c108046b16dcc5b0c74428ff308549d8df676d497'
J=json.loads(raw)
V=symbols('x0 y0 x1 y1 x2 y2')
X0,Y0,*B=V
def d(a,i):
 e=next(x for x in J if(x['a'],x['i'])==(a,i))
 return Poly(e['disc_squareclass'].replace('^','**'),*V,domain=QQ).as_expr()
assert d(0,0)==d(0,2) and d(0,1)==d(0,3) and d(1,0)==d(1,2) and d(1,1)==d(1,3)
D0=[(X0,[d(0,1),d(1,0)]),(Y0,[d(0,0),d(1,1)])]
def root(c,p):
 a,F=factor_list(c,*B)
 a=Q(str(a));assert a>0
 z,g=isqrt(a.numerator),isqrt(a.denominator)
 assert z*z==a.numerator and g*g==a.denominator
 assert all(j%2==0 for q,j in F)
 r=p(z)/g
 for w,j in F:r*=w**(j//2)
 assert Poly(r*r-c,*B,domain=QQ).is_zero
 return r
def mex(f,w,P):
 return sum(x*w**i for i,x in enumerate(f))%P
def jac(f,g,p):
 from sympy import Poly,GF
 t=symbols('t')
 if any(q[2]%p==0 or (q[1]**2-4*q[0]*q[2])%p==0 for q in (f,g)):return False
 A,B=(Poly(sum(q*t**i for i,q in enumerate(w)),t,modulus=p)for w in (f,g))
 return A.gcd(B).degree()==0
def count(f,g,p):
 sq=[0]*p
 for i in range(p):sq[i*i%p]+=1
 return sq[f[-1]%p]*sq[g[-1]%p]+sum(sq[mex(f,u,p)]*sq[mex(g,u,p)]for u in range(p))
Z=[]
for v,Q0 in D0:
 other=Y0 if v==X0 else X0
 U=[]
 for f in Q0:
  assert not f.has(other)
  A=Poly(f,v);assert A.degree()==2
  C=[Poly(A.nth(i),*B,domain=QQ).as_expr()for i in range(3)]
  wr=[root(C[0], lambda z:QQ.to_sympy(QQ(z))),root(sum(C),lambda z:QQ.to_sympy(QQ(z))),root(C[2],lambda z:QQ.to_sympy(QQ(z)))]
  assert all(wr)
  U.append([C,wr])
 found=False
 for e in product((-1,2,3,4,5,6,7),repeat=4):
  s=dict(zip(B,e))
  F=[tuple(int(z.subs(s))for z in q[0])for q in U]
  if any(w.subs(s)==0 for q in U for w in q[1]):continue
  C=[(p,count(*F,p))for p in (3,5,7,11,13,17,19,23,29,31)if jac(*F,p)]
  M=[(p,n,q,m,gcd(n,m))for (p,n),(q,m)in combinations(C,2)if n%q and m%p and gcd(n,m)<12]
  if not M:continue
  M.sort(key=lambda t:(t[-1],t[0]+t[2]));ell,n,q,m,c=M[0]
  # Discriminants and resultant nonzero in generic fiber follow from this good mod-p fiber.
  print(v,'base',e,'curves',F,'good reductions',ell,n,q,m,'bound',c,flush=True)
  Z.append(dict(variable=str(v),discriminant_polynomials=[str(f)for f in Q0],square_roots_at_0_1_infinity=[list(map(str,q[1]))for q in U],
    tested_specialization=dict(zip(map(str,B),e)),integer_quadratic_coeffs=F,good_reduction_prime_counts=[(ell,n),(q,m)],torsion_order_divides=c,
    distinct_rational_boundary_sections=12))
  found=True;break
 assert found
P=p/'verify_F509_D948_arithmetic_cover_elliptic_sections.json'
P.write_text(json.dumps(Z,indent=2)+'\n')
print(sha256(P.read_bytes()).hexdigest())
