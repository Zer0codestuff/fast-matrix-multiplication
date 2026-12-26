#!/usr/bin/env python3
from fractions import Fraction as F
import random, json
rng=random.Random(9261713);counts={}
def ck(k,b,n=1):assert b,k;counts[k]=counts.get(k,0)+n
class Z:
 __slots__=('a','b')
 def __init__(self,a=0,b=0):
  if isinstance(a,Z):self.a,self.b=a.a,a.b
  else:self.a,self.b=F(a),F(b)
 def __add__(x,y):
  y=Z(y);return Z(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __neg__(x):return Z(-x.a,-x.b)
 def __sub__(x,y):return x+-Z(y)
 def __rsub__(x,y):return Z(y)+-x
 def __mul__(x,y):
  y=Z(y);return Z(x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a)
 __rmul__=__mul__
 def __truediv__(x,y):
  y=Z(y);u=x*y.conj();d=y.abs2();return Z(u.a/d,u.b/d)
 def __rtruediv__(x,y):return Z(y)/x
 def __pow__(x,n):
  if n<0:return (1/x)**(-n)
  if n==0:return Z(1)
  y=x**(n//2);return y*y*(x if n%2 else 1)
 def conj(x):return Z(x.a,-x.b)
 def abs2(x):return x.a*x.a+x.b*x.b
 def __eq__(x,y):
  y=Z(y);return x.a==y.a and x.b==y.b
 def __bool__(x):return bool(x.a or x.b)
def mat(n,m,fn):return [[Z(fn(i,j))for j in range(m)] for i in range(n)]
def eye(n):return mat(n,n,lambda i,j:int(i==j))
def adj(A):return [[v.conj()for v in c]for c in zip(*A)]
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def mv(A,x):return [sum(a*b for a,b in zip(row,x))for row in A]
def sub(A,B):return [[a-b for a,b in zip(x,y)]for x,y in zip(A,B)]
def scale(A,a):return [[x*a for x in row]for row in A]
def solve(A,B):
 n=len(A);m=len(B[0]);H=[row[:]+b[:] for row,b in zip(A,B)]
 for i in range(n):
  p=next(j for j in range(i,n)if H[j][i]);H[i],H[p]=H[p],H[i];q=H[i][i];H[i]=[x/q for x in H[i]]
  for j in range(n):
   if j!=i:
    q=H[j][i];H[j]=[a-q*b for a,b in zip(H[j],H[i])]
 return [row[n:n+m]for row in H]
def det(A):
 n=len(A);H=[row[:]for row in A];D=Z(1)
 for i in range(n):
  p=next((j for j in range(i,n)if H[j][i]),None)
  if p is None:return Z(0)
  if p!=i:H[i],H[p]=H[p],H[i];D=-D
  q=H[i][i];D*=q
  for j in range(i+1,n):
   t=H[j][i]/q
   for l in range(i+1,n):H[j][l]-=t*H[i][l]
   H[j][i]=Z()
 return D
def comp(a):
 k=len(a);return mat(k,k,lambda i,j:-a[i]if j==k-1 else int(i==j+1))
def shift(b,j):return [b[(i-j)%len(b)]for i in range(len(b))]
def moment(b,l):return sum(x.conj()*y for x,y in zip(b,shift(b,l)))/len(b)
def dot(x,y):return sum(a.conj()*b for a,b in zip(x,y))
def scalev(x,a):return [v*a for v in x]
def pval(a,z):return sum(c*z**j for j,c in enumerate(a))
def sys(zs,x,k):
 n=len(zs);v=[[z.conj()**j for j in range(k)]for z in zs];G=mat(k,k,lambda i,j:sum(x[s]*v[s][i]*v[s][j].conj()for s in range(n))/n);c=[sum(x[s]*v[s][i]*zs[s]**k for s in range(n))/n for i in range(k)];a=[row[0]for row in solve(G,[[-t]for t in c])];return G,c,a,v
def add(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def normx(f,zs,x):return sum(x[i]*pval(f,z).abs2()for i,z in enumerate(zs))/len(zs)
def kernel(Ginv,z,w):
 k=len(Ginv);return sum(z**i*Ginv[i][j]*w.conj()**j for i in range(k)for j in range(k))
def pder(p,z):return sum(p[i]*i*z**(i-1)for i in range(1,len(p)))
def polydivide_root(p,l):
 q=[Z()for _ in range(len(p)-1)];q[-1]=p[-1]
 for j in range(len(q)-2,-1,-1):q[j]=p[j+1]+l*q[j+1]
 ck('synthetic_root_remainder',p[0]+l*q[0]==0);return q
units=[Z(1),Z(0,1),Z(-1),Z(0,-1)]
def test(zs,xs,k,roots=None):
 n=len(zs);G,c,a,vs=sys(zs,xs,k);p=a+[Z(1)];pstar=[z.conj()for z in p[::-1]];Gi=solve(G,eye(k));h=normx(p,zs,xs)
 ck('actual_orthogonal_residual',mv(G,a)==[-v for v in c],k)
 ck('positive_monic_norm',h>0)
 zbank=[Z(0),Z(F(1,3),F(-2,5)),Z(F(-1,4),F(1,7)),*zs[:3]]
 for z in zbank:
  for w in zbank:
   lhs=(1-z*w.conj())*kernel(Gi,z,w)*h;rhs=pval(pstar,z)*pval(pstar,w).conj()-pval(p,z)*pval(p,w).conj();ck('literal_CD_identity',lhs==rhs)
 if roots is not None:
  for l in roots:ck('actual_monic_root',pval(p,l)==0)
 for i in range(n):
  x=xs[:];x[i]=F(0);G0,c0,a0,vs0=sys(zs,x,k);p0=a0+[Z(1)];w=vs0[i];w0=mv(solve(G0,eye(k)),w);alpha=dot(w,w0)/n;q=[z*pval(p0,zs[i])/n for z in w0]+[Z()]
  ck('positive_rank_one_alpha',alpha.b==0 and alpha.a>0)
  for t in (F(1,11),xs[i],F(13,5)):
   x[i]=t;Gt,ct,at,vt=sys(zs,x,k);pt=at+[Z(1)];model=[u-t*v/(1+t*alpha)for u,v in zip(p0,q)];ck('actual_Mobius_polynomial_family',pt==model,k+1)
   for z in zbank[:3]:
    pz,qz=pval(p0,z),pval(q,z);den=qz-alpha*pz
    if den:
     t0=pz/den
     if 1+alpha*t0:ck('exact_rational_inverse_family',pz-t0*qz/(1+alpha*t0)==0)
  if roots is None:continue
  for l in roots:
   assert pval(p,l)==0
   v=polydivide_root(p,l);nv=normx(v,zs,xs);gam=1-l.abs2();Kll=kernel(Gi,l,l);pd=pder(p,l)
   ck('positive_left_kernel',Kll.b==0 and Kll.a>0)
   ck('actual_right_Pythagoras',h==gam*nv)
   cp2=nv*Kll.a/pd.abs2();ck('actual_projector_norm_identity',cp2==pval(pstar,l).abs2()/(gam**2*pd.abs2()))
   prod=F(1)
   for mu in roots:
    if mu!=l:
     a1=(1-mu.conj()*l).abs2();d1=(l-mu).abs2();ck('pseudohyperbolic_ratio_identity',a1==d1+gam*(1-mu.abs2()));prod*=a1/d1
   ck('actual_projector_product',prod==cp2)
   pi=xs[i]*pval(v,zs[i]).abs2()/(n*nv);dist2=(zs[i]-l).abs2()
   derivative=pval(p,zs[i])*kernel(Gi,l,zs[i])/(n*pd)
   ck('exact_relative_sensitivity_identity', (derivative*xs[i]).abs2()==cp2*dist2*pi**2)
   ck('weighted_Ritz_probability',sum(xs[j]*pval(v,zs[j]).abs2()/(n*nv)for j in range(n))==1)
   # Differentiate inverse rational branch; common roots are fixed under i.
   p0l,q0l=pval(p0,l),pval(q,l);den=q0l-alpha*p0l
   if den:
    R=p0l/den;Rd=(pder(p0,l)*den-p0l*(pder(q,l)-alpha*pder(p0,l)))/den**2
    ck('exact_current_inverse_parameter',R==xs[i])
    ck('actual_inverse_root_Derivative',Rd*derivative==1)
   else:ck('fixed_root_zero_derivative',p0l==0 and q0l==0 and derivative==0)
# Actual symmetric rational unit-circle measure: p=z^2-r^2, simple roots ±r.
for r in (F(1,10),F(1,2),F(9,10),F(999,1000),F(999999,1000000)):
 x=[1+r*r,1-r*r,1+r*r,1-r*r];test(units,x,2,[Z(r),Z(-r)])
# Larger actual k=4 with rational fourth-root lattices and reciprocal rotations.
# Balanced lattices kill moments l=1,2,3; mix means of zeta^4 to realize r^4.
for r in (F(1,4),F(3,4),F(999,1000)):
 t=F(1,3);u=Z((1-t*t)/(1+t*t),2*t/(1+t*t));v=(u**4).a
 # v<0 for this u. Positive mass on base lattice and both rotated lattices.
 A=2*(r**4-v)/(1-r**4);zs=units+[u*w for w in units]+[u.conj()*w for w in units];xs=[A]*4+[F(1)]*8;test(zs,xs,4,[Z(r)*u0 for u0 in units])
# General exact gap-free unitary labels, clustered and ordinary; CD & family
# without constructing numerical roots.
for rep in range(5):
 zs=[]
 for j in range(6):
  t=F(j+1,(2**rep)*101);zs.append(Z((1-t*t)/(1+t*t),2*t/(1+t*t)))
 xs=[F(rng.randrange(1,7),rng.randrange(1,5))for _ in zs]
 for k in (1,3,5):test(zs,xs,k)
# Degree count for rational derivative numerator: exact leading cancellation.
for k in range(1,20):
 P=[Z(rng.randrange(-3,4),rng.randrange(-2,3))for _ in range(k)]+[Z(1)];Q=[Z(rng.randrange(-4,5),rng.randrange(-3,4))for _ in range(k)]+[Z()];alpha=F(1,5);D=[q-alpha*p for p,q in zip(P,Q)];c=[Z()for _ in range(2*k)]
 for i in range(1,k+1):
  for j in range(k+1):c[i+j-1]+=i*(P[i]*D[j]-D[i]*P[j])
 ck('inverse_rational_derivative_degree',c[-1]==0)
# Forbidden relative interval logic exact rational geometry.
for u in (2,3,7,100,10000):
 for t in (F(1,2**40),F(3,7),F(2**80),F(1)):
  for a in range(-5,6):
   for b in (-1,0,1):
    w=Z(t*(1+F(a,2*u)),t*F(b,u));d=(Z(t)-w).abs2()
    if d<(t/u)**2:
     ck('relative_forbidden_interval',w.a>0 and w.a/(1+F(1,u))<t<w.a/(1-F(1,u)))
    else:ck('relative_comparison_outside',d>=(t/u)**2)
  ck('exact_log_interval_ratio',(1+F(1,u))/(1-F(1,u))==F(u+1,u-1))
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
