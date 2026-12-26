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
import itertools

def madd(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def grid(h,M):return [h*F(2*j-(M-1),M)for j in range(M)]
def proj(X):return mul(X,mul(inv(mul(adj(X),X)),adj(X)))
def tr(A):return sum(A[i][i]for i in range(len(A)))
# Actual finite shifted grid intervals in the complex plane. Include forbidden
# points exactly on a grid node, completely off the real axis and barely close.
for M in (2,4,8,16,32,64):
 for h in (F(1,8),F(1,2**30),F(3,128)):
  for shift in (F(0),F(7,11),F(-2,3)):
   xs=[shift+x for x in grid(h,M)];ck('literal_uniform_grid_size_spacing',len(set(xs))==M and all(xs[i+1]-xs[i]==2*h/M for i in range(M-1)),M)
   for pos in (-1,0,M//2,M-1,M+1):
    x=xs[0]+2*h*pos/M
    for rad in (h/F(16*M),h/F(M),h/4,h,2*h):
     for im in (F(0),rad/2,rad,2*rad):
      w=Z(x,im);q=sum((Z(v)-w).abs2()<rad*rad for v in xs);ck('exact_discrete_complex_interval_bound',q<=M*rad/h+1)
# Actual k=1 finite grid with bad equality and identically-zero conditional
# fibers. Real or complex G, diagonal A, exact physical generalized root.
for mode in ('real','complex'):
 for M in (2,4,8):
  h=F(1,16);xs=grid(h,M);A=diag([Z(-2),Z(3)]);labels=[Z(-2),Z(3)]
  if mode=='real':base=[Z(1),Z(h/M)];coords=[(0,Z(1)),(1,Z(1))]
  else:base=[Z(1),Z(h/M,h/M)];coords=[(0,Z(1)),(0,Z(0,1)),(1,Z(1)),(1,Z(0,1))]
  n=len(coords);bad=0;badfibers=0;good=0
  # Enumerate literal finite samples, including actual exact bad labels.
  for tup in itertools.product(xs,repeat=n):
   g=base[:]
   for q,(i,p)in enumerate(coords):g[i]+=p*tup[q]
   G=[[z]for z in g];M0=dot(g,g);ck('finite_bank_rank',M0.b==0 and M0.a>=F(1,2));p=[pc(A,G,z)for z in labels];isbad=any(not x for x in p);bad+=int(isbad)
   # Use the actual coordinate perturbation polynomial. Identically zero
   # fibers imply full current sample is bad, not an independence claim.
   for i,phase in coords:
    poly=[tcoef(A,G,z,i,0,phase)for z in labels];fiber=any(degree(row)<0 for row in poly)
    if fiber:ck('actual_identically_zero_fiber_is_bad',isbad);badfibers+=1
   if isbad:continue
   good+=1
   if good>min(40,M**n):continue
   lmb=dot(g,mv(A,g))/M0;ck('actual_finite_sample_off_label',lmb not in labels and pc(A,G,lmb)==0)
   r=mv(A,g);u=vsub(r,vscale(g,lmb));v=vsub(mv(adj(A),g),vscale(g,lmb.conj()));
   for i,phase in coords:
    pred=(phase.conj()*u[i]+v[i].conj()*phase)/M0;tc=tcoef(A,G,lmb,i,0,phase);ck('actual_finite_sample_implicit_derivative',-tc[1]/M0==pred)
  ck('actual_bad_and_good_discrete_samples',bad>0 and good>0 and badfibers>0)
  ck('actual_finite_schwartz_zippel_union_bound',bad<=4*M**(n-1))
# General bivariate degree bound on a dense nonnormal rational A (k=2),
# actual finite-grid shifted bank, exact leading/evaluation/discriminant polys.
for real in (True,False):
 for rep in range(10):
  n=4;k=2;M=8;h=F(1,64);xs=grid(h,M);labels=[Z(i+1,0 if real else (i-1)**2)for i in range(n)];S=eye(n)
  for i in range(n):
   for j in range(i+1,n):S[i][j]=Z(rng.randrange(-4,5),0 if real else rng.randrange(-4,5))
  A=mul(S,mul(diag(labels),inv(S)));B=mat(n,k,lambda i,j:int(i==j));E=mat(n,k,lambda i,j:Z(rng.choice(xs),0 if real else rng.choice(xs)));G=madd(B,E);M0=mul(adj(G),G);ck('literal_perturbation_gram_full_rank',det(M0).a>0)
  for i,j,phase in ((0,0,Z(1)),(3,1,Z(1)if real else Z(0,1))):
   zs=[Z(z)for z in range(k+1)];V=mat(k+1,k+1,lambda h,l:zs[h]**l);coef=solve(V,[tcoef(A,G,z,i,j,phase)for z in zs]);dd=discriminant(coef);ck('actual_finite_grid_discriminant_degree',degree(dd)<=4*k-4)
   for z in labels:
    p=[sum(coef[q][j]*z**q for q in range(k+1))for j in range(3)];ck('actual_finite_grid_label_degree',degree(p)<=2)
   for ds in (xs[0],xs[-1],xs[M//2]):
    t=Z(ds);co=[pval(row,t)for row in coef];ck('actual_shifted_grid_determinant_polynomial',pc(A,G,Z(1,2),i,j,phase,t)==pval(co,Z(1,2)));ck('actual_shifted_grid_discriminant_value',pval(dd,t)==discriminant([[z]for z in co])[0])
# Construct actual nearby rational flag. Projector Frobenius difference and
# one-sided residual imply the spectral distance assertion (stronger exact
# Frobenius cap here because perturbation chose an entrywise safe scale).
for real in (True,False):
 for n in range(3,10):
  M=8;eta=F(1,8);h=eta/F(4*n);xs=grid(h,M);u=[Z(rng.randrange(1,6))for _ in range(n)];U=sub(eye(n),mat(n,n,lambda i,j:2*u[i]*u[j]/dot(u,u)));sc=[F(1,2)if i%3==0 else F(2)if i%3==1 else F(1)for i in range(n)];B=mul(U,diag(sc));E=mat(n,n,lambda i,j:Z(rng.choice(xs),0 if real else rng.choice(xs)));G=madd(B,E);ck('literal_finite_entry_perturbation_norm',fnorm2(E)<=eta*eta)
  for k in range(1,n):
   Bk=[r[:k]for r in B];Gk=[r[:k]for r in G];Q=[r[:k]for r in U];P=proj(Bk);Ph=proj(Gk);R=mul(sub(eye(n),Ph),Q)
   ck('actual_literal_projector_idempotent',mul(P,P)==P and mul(Ph,Ph)==Ph,n*n*2)
   ck('actual_principal_sine_frobenius_guard',fnorm2(R)<=4*eta*eta)
   ck('actual_projector_difference_identity',fnorm2(sub(P,Ph))==2*fnorm2(R))
# Exact degree and probability ledger with sufficiently large absolute constants.
for n in range(2,100):
 for m in (1,n//2,n):
  S=sum(2*n*k*(k+n)for k in range(1,m+1)if k<n);D=sum(2*k*(n+1)+4*k*(k-1)for k in range(1,m+1)if k<n)
  ck('finite_grid_global_bad_degree_bound',D<=4*n**3);ck('finite_grid_pooled_inverse_distance_budget',S<=2*n*m*m*(m+n))
  for delta in (F(1,3),F(1,2**12)):
   h=F(1,64*n);M=2**((int(256*n**4/delta)).bit_length());T=128*max(S,1)/(h*delta)
   ck('exact_grid_union_tail_ledger',S/(h*T)+F(S,M)<=delta/8);ck('exact_grid_truncated_square_ledger',2*S/(h*T)+F(S,M)<=delta/8);ck('exact_grid_global_bad_ledger',F(D,M)<=delta/8)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
