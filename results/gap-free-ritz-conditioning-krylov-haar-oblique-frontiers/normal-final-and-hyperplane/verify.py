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
def diag(d):return mat(len(d),len(d),lambda i,j:d[i]if i==j else 0)
def norm2(x):return sum(v.abs2()for v in x)
def prod(a):
 p=Z(1)
 for x in a:p*=x
 return p
def hyper(zs,us):
 s=len(zs);A=diag(zs);V=mat(s,s-1,lambda i,j:int(i==j)if i<s-1 else -us[j].conj()/us[-1].conj());G=mul(adj(V),V);C=solve(G,mul(adj(V),mul(A,V)));return G,C,V
for s in range(3,10):
 for rep in range(8):
  U=[Z(rng.randrange(1,6))for _ in range(s)];y=[x.abs2()for x in U];rs=[Z(rng.randrange(-7,8),rng.randrange(-7,8))for _ in range(s-1)];rs.append(-sum(y[j]*rs[j]for j in range(s-1))/y[-1]);
  if any(not x for x in rs)or any(rs[i]==rs[j]for i in range(s)for j in range(i)):continue
  l=Z(F(rng.randrange(-9,10),7),F(rng.randrange(-9,10),11));zs=[l-1/r for r in rs];t=sum(y);G,C,V=hyper(zs,U);ck('literal_hyperplane_orthogonality',all(dot(U,q)==0 for q in zip(*V)),s-1)
  for z in [Z(j,F(j%3,7))for j in range(s)]+[l]:
   p=sum(y[i]*prod(z-zs[j]for j in range(s)if j!=i)for i in range(s))/t;ck('actual_hyperplane_secular_char',det(sub(scale(eye(s-1),z),C))==p)
  ck('actual_exact_secular_root',sum(y[i]/(l-zs[i])for i in range(s))==0)
  # Both normal left and right eigenvectors are physical vectors, not merely
  # coordinates in the nonorthonormal V bank.
  r=[U[i]/(zs[i]-l)for i in range(s)];ell=[U[i]/(zs[i].conj()-l.conj())for i in range(s)]
  ck('both_physical_orthogonal',dot(U,r)==dot(U,ell)==0,2)
  ck('physical_right_residual',all((zs[i]-l)*r[i]==U[i]for i in range(s)),s)
  ck('physical_left_residual',all((zs[i].conj()-l.conj())*ell[i]==U[i]for i in range(s)),s)
  h=sum(y[i]/(l-zs[i]).abs2()for i in range(s));D=sum(y[i]/(l-zs[i])**2 for i in range(s));
  if not D:continue
  ck('secular_projector_identity_exact',norm2(r)*norm2(ell)/dot(ell,r).abs2()==h*h/D.abs2());cond2=h*h/D.abs2()
  pis=[]
  for i in range(s):
   dl=(1/(l-zs[i]))/D;pi=y[i]/(l-zs[i]).abs2()/h;pis.append(pi)
   ck('normal_relative_derivative_squared', (y[i]*dl).abs2()==cond2*pi*pi*(l-zs[i]).abs2())
   rv=-(l-zs[i])*sum(y[j]/(l-zs[j])for j in range(s)if j!=i)
   Rd=-sum(y[j]/(l-zs[j])for j in range(s)if j!=i)+(l-zs[i])*sum(y[j]/(l-zs[j])**2 for j in range(s)if j!=i)
   ck('literal_secular_inverse',rv==y[i]);ck('literal_inverse_derivative',Rd*dl==1)
  ck('normal_right_profile_probability',sum(pis)==1 and min(pis)>0)
# Actual final Krylov complement for arbitrary complex rational labels and
# complex rational starting vector; no root of unity or small-gap assumption.
for s in range(2,12):
 for rep in range(5):
  zs=[Z(F(i+1,2**rep),F(i*i+rep,7))for i in range(s)];beta=[Z(rng.randrange(1,7),rng.randrange(-3,4))for _ in zs];Pprime=[prod(zs[i]-zs[j]for j in range(s)if i!=j)for i in range(s)]
  for j in range(s-1):ck('Lagrange_leading_coefficient_zero',sum(zs[i]**j/Pprime[i]for i in range(s))==0)
  u=[1/(beta[i].conj()*Pprime[i].conj())for i in range(s)];V=mat(s,s-1,lambda i,j:beta[i]*zs[i]**j);G=mul(adj(V),V);A=diag(zs);C=solve(G,mul(adj(V),mul(A,V)))
  ck('actual_reciprocal_barycentric_complement',all(dot(u,q)==0 for q in zip(*V)),s-1)
  y=[q.abs2()for q in u];ck('reciprocal_weights_exact',y==[1/(beta[i].abs2()*Pprime[i].abs2())for i in range(s)],s)
  for z in (Z(0),Z(F(3,5),F(2,7)),Z(-3,5)):
   p=sum(y[i]*prod(z-zs[j]for j in range(s)if j!=i)for i in range(s))/sum(y);ck('actual_Krylov_complement_char',det(sub(scale(eye(s-1),z),C))==p)
# Relative log interval exact real geometry for arbitrary huge or tiny scale.
for u in (2,3,7,100,10000):
 for t in (F(1,2**40),F(3,7),F(2**80),F(1)):
  for a in range(-5,6):
   for b in (-1,0,1):
    w=Z(t*(1+F(a,2*u)),t*F(b,u));d=(Z(t)-w).abs2()
    if d<(t/u)**2:ck('relative_forbidden_interval',w.a>0 and w.a/(1+F(1,u))<t<w.a/(1-F(1,u)))
    else:ck('relative_comparison_outside',d>=(t/u)**2)
# Literal multiplicity-block reduction of the ordinary normal hyperplane.
for ms in ([2,3],[1,3,2],[4,2,1,2],[2,2,2,2,2]):
 s=len(ms);n=sum(ms);zs=[Z(i+1,F((i+1)**2,7))for i in range(s)];labs=[z for z,m in zip(zs,ms)for _ in range(m)];A=diag(labs);u=[Z(rng.randrange(1,6),rng.randrange(-3,4))for _ in range(n)];bins=[];a=0
 for m in ms:bins.append(list(range(a,a+m)));a+=m
 # The fixed invariant complement is orthogonal to each projected u_i independently.
 fixed=[];fixedlabs=[];B=[]
 for i,I in enumerate(bins):
  b=[u[j]if j in I else Z()for j in range(n)];B.append(b)
  for j in I[:-1]:
   v=[Z(int(h==j))for h in range(n)];v[I[-1]]=-u[j].conj()/u[I[-1]].conj();fixed.append(v);fixedlabs.append(zs[i])
 ys=[norm2(v)for v in B];small=[ [Z(int(i==j))if i<s-1 else Z(-ys[j]/ys[-1])for j in range(s-1)]for i in range(s)];W=mul([list(r)for r in zip(*B)],small)
 for v in fixed:ck('fixed_multiplicity_orthogonality',dot(u,v)==0)
 for v,l in zip(fixed,fixedlabs):ck('fixed_invariant_scalar_block',mv(A,v)==[l*x for x in v],n)
 ck('reduced_hyperplane_full_normal',all(dot(u,w)==0 for w in zip(*W)),s-1)
 if fixed:ck('literal_orthogonal_fixed_and_reduced_banks',mul(adj([list(r)for r in zip(*fixed)]),W)==mat(len(fixed),s-1,lambda i,j:0),len(fixed)*(s-1))
 H=solve(mul(adj(W),W),mul(adj(W),mul(A,W)))
 for z in (Z(0),Z(1,2),Z(-2,3)):
  pp=sum(ys[i]*prod(z-zs[j]for j in range(s)if j!=i)for i in range(s))/sum(ys);ck('actual_multiplicity_reduced_secular_char',det(sub(scale(eye(s-1),z),H))==pp)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
