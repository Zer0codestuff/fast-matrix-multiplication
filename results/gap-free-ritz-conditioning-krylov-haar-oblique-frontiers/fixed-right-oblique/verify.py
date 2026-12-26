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

def diag(d):return mat(len(d),len(d),lambda i,j:d[i]if i==j else 0)
def dot(x,y):return sum(a.conj()*b for a,b in zip(x,y))
def norm2(x):return sum(v.abs2()for v in x)
def fnorm2(X):return sum(norm2(row)for row in X)
def col(X,j):return [row[j]for row in X]
def vsub(x,y):return [a-b for a,b in zip(x,y)]
def vscale(x,a):return [v*a for v in x]
def pval(a,z):return sum(c*z**j for j,c in enumerate(a))
def prod(a):
 c=Z(1)
 for x in a:c*=x
 return c
def inv(A):return solve(A,eye(len(A)))
def pc(A,G,z,i=None,j=None,phase=Z(1),t=Z()):
 n=len(G);R=[row[:]for row in G];L=adj(G)
 if i is not None:R[i][j]+=phase*t;L[j][i]+=phase.conj()*t
 return det(mul(L,mul(sub(scale(eye(n),z),A),R)))
def tcoef(A,G,z,i,j,phase):
 f=pc(A,G,z);p=pc(A,G,z,i,j,phase,Z(1));m=pc(A,G,z,i,j,phase,Z(-1));return [f,(p-m)/2,(p+m)/2-f]
def pplus(a,b):return [(a[i]if i<len(a)else Z())+(b[i]if i<len(b)else Z())for i in range(max(len(a),len(b)))]
def pscale(a,x):return [v*x for v in a]
def pmul(a,b):
 c=[Z()for _ in range(len(a)+len(b)-1)]
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def ppow(a,n):
 p=[Z(1)]
 for _ in range(n):p=pmul(p,a)
 return p
def degree(a):return max((i for i,c in enumerate(a)if c),default=-1)
def discriminant(c):
 if len(c)==3:
  d,b,a=c;return pplus(ppow(b,2),pscale(pmul(a,d),-4))
 if len(c)==4:
  d,c0,b,a=c
  terms=[pmul(ppow(b,2),ppow(c0,2)),pscale(pmul(a,ppow(c0,3)),-4),pscale(pmul(ppow(b,3),d),-4),pscale(pmul(ppow(a,2),ppow(d,2)),-27),pscale(pmul(pmul(a,b),pmul(c0,d)),18)]
  p=[Z()]
  for t in terms:p=pplus(p,t)
  return p
 raise ValueError('degree')

def madd(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def ob(A,R,L,z,i=None,j=None,phase=Z(1),t=Z()):
 T=adj(L)
 if i is not None:T[j][i]+=phase.conj()*t
 return det(mul(T,mul(sub(scale(eye(len(A)),z),A),R)))
def grid(h,M):return [h*F(2*j-(M-1),M)for j in range(M)]
for real in (True,False):
 for k in (2,3):
  for rep in range(7):
   n=2*k;eta=F(1,8);h=eta/(4*n);xs=grid(h,8);v=[Z(rng.randrange(1,5))for _ in range(n)];U=sub(eye(n),mat(n,n,lambda i,j:2*v[i]*v[j]/dot(v,v)));R=[[U[i][j]for j in range(k)]for i in range(n)];E=mat(n,k,lambda i,j:Z(rng.choice(xs),0 if real else rng.choice(xs)));L=madd(R,E);M=mul(adj(L),R);ck('literal_left_perturbation',fnorm2(E)<=eta*eta and fnorm2(sub(M,eye(k)))<=eta*eta)
   lam=[Z(F(i+1,2**(rep+1)),0 if real else F(i*i+rep,7))for i in range(k)];V=eye(k)
   for i in range(k):
    for j in range(i+1,k):V[i][j]=Z(rng.randrange(-4,5),0 if real else rng.randrange(-4,5))
   C=mul(V,mul(diag(lam),inv(V)));X=[Z(5+i,0 if real else rep)for i in range(k)];Y=[Z(-6-i,0 if real else -rep-i)for i in range(k)];labels=X+Y
   # Right space R, oblique null complement Z, and fixed-left generalized
   # pencil realized by a literal prescribed top compression C.
   Qp=[[U[i][k+j]for j in range(k)]for i in range(n)];Zbank=sub(Qp,mul(R,mul(inv(M),mul(adj(L),Qp))));J=[r+z for r,z in zip(R,Zbank)];ck('literal_oblique_complement',mul(adj(L),Zbank)==mat(k,k,lambda i,j:0),k*k)
   S0=mat(n,n,lambda i,j:int(i==j%k)if i<k else ((X[j%k]if j<k else Y[j%k])*int(i%k==j%k)-C[i%k][j%k]));S=mul(J,S0);A=mul(S,mul(diag(labels),inv(S)));B=mul(adj(L),mul(A,R));H=mul(inv(M),B)
   ck('actual_oblique_prescribed_compression',H==C,k*k);ck('literal_physical_diagonalizer',mul(A,S)==mul(S,diag(labels)),n*n)
   QH=mul(adj(R),mul(A,R));P=mul(R,adj(R));res=mul(sub(eye(n),P),mul(A,R));ck('exact_ordinary_ritz_difference',sub(H,QH)==mul(inv(M),mul(adj(E),res)),k*k)
   ck('exact_relative_residual_norm_guard',fnorm2(sub(H,QH))*(1-eta)**2<=eta*eta*fnorm2(res))
   for z in labels:
    Z0=mul(sub(scale(eye(n),z),A),R);detgram=det(mul(adj(Z0),Z0));ck('no_input_eigenvector_in_right_space',detgram.a>0 and detgram.b==0);ck('literal_nonzero_label_evaluation_witness',ob(A,R,Z0,z)==detgram)
   for z in [Z(j,F(j%3,5))for j in range(k+1)]+lam:ck('actual_characteristic_pencil',ob(A,R,L,z)==det(M)*prod(z-l for l in lam))
   KF2=fnorm2(S)*fnorm2(inv(S));LF2=fnorm2(L);Vi=adj(inv(V))
   for j0,lmb in enumerate(lam):
    x=col(V,j0);y=col(Vi,j0);a=mv(inv(adj(M)),y);D=dot(y,x);r=mv(R,x);u=vsub(mv(A,r),vscale(r,lmb));c2=norm2(x)*norm2(y)/D.abs2();d2=min((lmb-z).abs2()for z in labels);ck('actual_left_pair_normalization',mv(adj(M),a)==y,k)
    fz=det(M)*prod(lmb-z for j,z in enumerate(lam)if j!=j0);total=0
    for i in range(n):
     for j in range(k):
      for phase in ([Z(1)]if real else [Z(1),Z(0,1)]):
       p=ob(A,R,L,lmb,i,j,phase,Z(1));m=ob(A,R,L,lmb,i,j,phase,Z(-1));der=(p-m)/2;dl=phase.conj()*a[j].conj()*u[i]/D
       ck('physical_generalized_oblique_derivative',-der/fz==dl);ck('literal_affine_scalar_polynomial',ob(A,R,L,lmb,i,j,phase,Z(3,2))==der*Z(3,2));total+=dl.abs2()
    ck('exact_oblique_all_parameter_gradient',total*D.abs2()==(1 if real else 2)*norm2(a)*norm2(u));ck('actual_oblique_gap_free_gradient_lower',total*KF2*LF2>=c2*d2)
   for z in (Z(0),Z(1,2),Z(-2,3)):
    p=ob(A,R,L,z,0,0,Z(1),Z(1));m=ob(A,R,L,z,0,0,Z(1),Z(-1));f=ob(A,R,L,z);ck('literal_affine_all_z',p+m==2*f and ob(A,R,L,z,0,0,Z(1),Z(2,1))==f+(p-m)*Z(2,1)/2)
# Actual subspace contains exact eigenvector at the limit: keep R,L unchanged
# and rotate A by explicit rational near-identity orthogonal Givens pair.
for mode in ('real','complex'):
 for rep in range(12):
  R=[[Z(1)],[Z()]];L=[[Z(1)],[Z(F(1,64),0 if mode=='real'else F(1,128))]];labels=[Z(2),Z(5,0 if mode=='real'else 1)];A=diag(labels);M=mul(adj(L),R);ck('original_forced_exact_ritz_root',mul(inv(M),mul(adj(L),mul(A,R)))==[[labels[0]]])
  t=F(1,2**(rep+2));c=Z((1-t*t)/(1+t*t));s=Z(2*t/(1+t*t));U=[[c,-s],[s,c]];At=mul(U,mul(A,adj(U)));ck('literal_orthogonal_approximant',mul(adj(U),U)==eye(2),4)
  for z in labels:
   Z0=mul(sub(scale(eye(2),z),At),R);ck('approximant_no_exact_trial_eigenvector',fnorm2(Z0)>0);ck('actual_approximant_nonzero_label_witness',ob(At,R,Z0,z)!=0)
  ck('actual_oblique_convergence_bound',fnorm2(sub(mul(inv(M),mul(adj(L),mul(At,R))),[[labels[0]]]))<=fnorm2(L)*fnorm2(sub(At,A)))
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
