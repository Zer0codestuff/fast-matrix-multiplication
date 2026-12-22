"""Find completely moved rational palettes by residual hyperplane points on the two elliptic curves."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import isqrt
from hashlib import sha256
from flint import fmpq as Qf, fmpq_mat as M, fmpq_poly as P
from sympy import symbols,Poly,QQ
import json
p=Path(__file__).parent
P0=p/'verify_F509_D948_arithmetic_cover_elliptic_sections.json'
raw0=P0.read_bytes();assert sha256(raw0).hexdigest()=='df9b55ef1ed30ac5574bd9dbcc790ee5176e5f3632461c6a1b9ecdf946c0d0de'
D=json.loads(raw0);x0,y0,x1,y1,x2,y2=symbols('x0 y0 x1 y1 x2 y2')
keys=(x1,y1,x2,y2)
sg=list(product((-1,1),repeat=2))
def root(q):
 n,d=int(q.numerator),int(q.denominator)
 assert n>=0
 a,b=isqrt(n),isqrt(d)
 assert a*a==n and b*b==d
 return Qf(a,b)
def pts(D,b):
 v=x0 if D['variable']=='x0' else y0
 Z=[Poly(w,(v,*keys),domain=QQ).as_expr().subs(dict(zip(keys,b)))for w in D['discriminant_polynomials']]
 G=[P([Qf(str(Poly(w,v).nth(i)))for i in range(3)])for w in Z]
 assert all(q.degree()==2 for q in G)
 f,g=G
 zeros=[root(q[0])for q in G];ones=[root(q(1))for q in G];infs=[root(q[2])for q in G]
 assert all(zeros+ones+infs)
 T=set()
 for (a0,b0),(a1,b1),(a2,b2) in product(sg,repeat=3):
  C=M([[0,1,a0*zeros[0],b0*zeros[1]],[1,1,a1*ones[0],b1*ones[1]],[1,0,a2*infs[0],b2*infs[1]]])
  R,r=C.rref()
  if r!=3:continue
  I=[next(i for i in range(4)if R[j,i])for j in range(3)]
  j=next(i for i in range(4)if i not in I)
  N=[Qf(0)]*4;N[j]=1
  for k,i in enumerate(I):N[i]=-R[k,j]
  a,b,c,d=N
  if not c or not d:continue
  h=P([b,a]);w=c*c*f-h*h-d*d*g
  e=w*w-4*d*d*h*h*g
  assert e.degree()<=3 and not e(0) and not e(1)
  if e.degree()!=3:continue
  u=e[1]/e[3]
  # e=const*u*(u-1)*(u-root); linear coefficient equals const*root.
  assert not e(u)
  if u in (-1,0,1)or not h(u):continue
  v=w(u)/(2*d*h(u));r=-(h(u)+d*v)/c
  assert r*r==f(u) and v*v==g(u)
  if r and v:T.add((str(u),str(r),str(v)))
 return sorted(T,key=lambda k:sum(abs(Q(s).numerator).bit_length()+Q(s).denominator.bit_length()for s in k))
out=[]
for b in [(2,3,4,5),(-2,3,-2,-3),(-2,2,2,-3),(3,2,-2,3),(2,3,2,3),(3,4,5,6),(-1,2,-1,-1)]:
 X,Y=[pts(d,b)for d in D]
 print(b,len(X),len(Y),X[:1],Y[:1],flush=True)
 for u,v in product(X[:2],Y[:2]):
  T=(u[0],v[0],*map(str,b))
  out.append(dict(t=T,roots_x0=u[1:],roots_y0=v[1:]))
out.sort(key=lambda e:(sum(x=='-1'for x in e['t']),sum(abs(Q(s).numerator).bit_length()+Q(s).denominator.bit_length()for s in e['t'])))
p=p/'scout_F510_elliptic_planes_fully_moved_rational_palettes.json'
p.write_text(json.dumps(out,indent=2)+'\n')
print(sha256(p.read_bytes()).hexdigest(),len(out))
