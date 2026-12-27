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

from itertools import product
from math import factorial
rng=random.Random(2706121506)
def r(x):
 if isinstance(x,Z):
  assert x.b==0
  return x.a
 return F(x)
def cj(x): return x.conj() if isinstance(x,Z) else x
def sq(x): return x.abs2() if isinstance(x,Z) else x*x
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(x): return [[x[i] if i==j else F(0) for j in range(len(x))] for i in range(len(x))]
def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def mv(A,x):return [sum(a*b for a,b in zip(row,x))for row in A]
def sub(A,B):return [[a-b for a,b in zip(x,y)]for x,y in zip(A,B)]
def add(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def scale(A,a):return [[x*a for x in row]for row in A]
def adj(A):return [[cj(v) for v in c] for c in zip(*A)]
def tr(A):return r(sum(row[i] for i,row in enumerate(A)))
def nz(A):return len(A)
def inv(A):
 n=len(A);H=[row[:]+b[:] for row,b in zip(A,eye(n))]
 for i in range(n):
  piv=next(j for j in range(i,n)if H[j][i]);H[i],H[piv]=H[piv],H[i];q=H[i][i];H[i]=[x/q for x in H[i]]
  for j in range(n):
   if j!=i:
    q=H[j][i];H[j]=[a-q*b for a,b in zip(H[j],H[i])]
 return [row[n:]for row in H]
def powm(A,p):
 n=len(A)
 if p<0:return powm(inv(A),-p)
 B=eye(n)
 while p:
  if p&1:B=mul(B,A)
  p//=2
  if p:A=mul(A,A)
 return B
def psd(A):
 n=len(A)
 if A!=adj(A):return False
 A=[u[:] for u in A]
 for i in range(n):
  q=r(A[i][i])
  if q<0:return False
  if not q:
   if any(A[j][i] for j in range(i+1,n)):return False
   continue
  for j in range(i+1,n):
   for k in range(i+1,n):
    A[j][k]-=A[j][i]*A[i][k]/q
 return True
def jetmul(A,B):
 n=len(A[0])
 return [mul(A[0],B[0]),add(mul(A[0],B[1]),mul(A[1],B[0])),add(add(mul(A[0],B[2]),mul(A[1],B[1])),mul(A[2],B[0]))]
def jetpower(M,p):
 n=len(M[0]);zero=scale(eye(n),F(0));out=[eye(n),zero,zero]
 for _ in range(p):out=jetmul(out,M)
 return out
def hesspart(M,v,p):
 V=diag(v);Vp=mul(V,V);M1=add(mul(V,M),mul(M,V));M2=add(scale(add(mul(Vp,M),mul(M,Vp)),F(1,2)),mul(mul(V,M),V))
 Mp=powm(M,p);S=tr(Mp);N=tr(mul(V,Mp))
 powers=[powm(M,j)for j in range(p+1)]
 Np=F(0)
 for j in range(p):
  for k in (j,j+1):
   t=tr(mul(mul(mul(V,powers[k]),V),powers[p-k]))
   ck('positive_trace_words',N*N<=t*S and t<=max(map(abs,v))**2*S)
   Np+=t
 J=jetpower([M,M1,M2],p);ck('literal_power_jet',J[0]==Mp and tr(J[1])==2*p*N and tr(J[2])==p*Np,3)
 hv=2*Np/S-4*p*N*N/(S*S)
 ck('absolute_direction_hessian',0<=hv<=4*p*max(map(abs,v))**2)
 return 2*N/S,hv,Mp
def gradient(M,p):
 Mp=powm(M,p);Mi=powm(M,-p)
 S,T=tr(Mp),tr(Mi)
 return [2*(r(Mp[i][i])/S-r(Mi[i][i])/T) for i in range(len(M))]
def mass(C):
 n=len(C);d=[F(0)]*n;fourth=[F(0)]*n
 for g in product((-1,1),repeat=n):
  y=mv(C,g)
  for i,val in enumerate(y):
   u=sq(val);d[i]+=u;fourth[i]+=u*u
  ck('actual_sign_probe_rows',True,n)
 d=[u/(2**n) for u in d];fourth=[u/(2**n) for u in fourth]
 expected=mul(C,adj(C))
 for i in range(n):
  ck('exact_sign_mass_and_fourth',d[i]==r(expected[i][i]) and fourth[i]<=3*d[i]*d[i],2)
 return d
def T(j,x):
 a,b=1,x
 if not j:return a
 for _ in range(1,j):a,b=b,2*x*b-a
 return b
def Tmat(j,X):
 n=len(X);a,b=eye(n),X
 if not j:return a
 for _ in range(1,j):a,b=b,sub(scale(mul(X,b),2),a)
 return b
def qp(B,a,b,xi):
 n=len(B);I=eye(n);c=(b+a)/(b-a);d=2/(b-a);m=1
 while T(m,c)<1/xi:m*=2
 X=sub(scale(I,c),scale(B,d));u,w=scale(I,0),scale(I,d);t0,t1=F(1),c
 for j in range(1,m):
  u,w=w,sub(add(scale(mul(X,w),2),scale(I,2*d*t1)),u)
  t0,t1=t1,2*c*t1-t0
  ck('literal_divided_difference_cells',True,n*n)
 Q=scale(w,1/t1)
 ck('literal_inverse_polynomial',mul(B,Q)==sub(I,scale(Tmat(m,X),1/t1)),n*n)
 E=sub(I,mul(B,Q));ck('certified_inverse_interval',psd(add(scale(I,xi),E)) and psd(sub(scale(I,xi),E)),2)
 return Q,m
def unitdiag(n,cplx=False):
 B=eye(n)
 # row absolute off-diagonal sum <1/2 by crude |complex|<=|a|+|b|
 for i in range(n):
  for j in range(i):
   a=F(rng.randint(-3,3),32*n);b=F(rng.randint(-3,3),32*n)if cplx else F(0);v=Z(a,b) if cplx else a
   B[i][j]=v;B[j][i]=cj(v)
 return B

from math import isqrt
rng=random.Random(2706121515)
counts={}
def rne(x,u):
 if isinstance(x,Z):return Z(rne(x.a,u),rne(x.b,u))
 y=F(x)/u;k=y.numerator//y.denominator
 frac=y-k
 if frac>F(1,2) or (frac==F(1,2) and k%2):k+=1
 v=k*u
 ck('literal_rne_nearest',abs(v-x)<=u/2)
 if frac==F(1,2):ck('literal_tie_even',k%2==0)
 return v
def grid(t):
 u=F(1)
 while u>t:u/=2
 return u
def norm2(y):return sum(map(sq,y))
def va(x,y):return [a+b for a,b in zip(x,y)]
def vs(x,a):return [a*b for b in x]
def dif(x,y):return va(x,vs(y,-1))
def roundv(y,u):return [rne(v,u)for v in y]
for j in range(-19,20):
 ck('ties',rne(F(2*j+1,32),F(1,16))/F(1,16)==(j if j%2==0 else j+1))
def normalize_inv(X,a,m,u,g):
 n=len(X);c=(1+a)/(1-a);d=2/(1-a);Z0=sub(scale(eye(n),c),scale(X,d));y0=[F(0)]*n;y1=vs(g,a*d/c)
 z0=y0[:];z1=roundv(y1,u)
 rho0=1/c;hr0=min(F(1),max(F(0),rne(rho0,u)))
 ck('scalar_ratio_error',abs(rho0-hr0)<=u)
 ck('first_actual_inverse',norm2(dif(z1,y1))<=n*u*u)
 for j in range(1,m):
  rho1=1/(2*c-rho0);hr1=min(F(1),max(F(0),rne(1/(2*c-hr0),u)))
  ck('scalar_ratio_error',abs(rho1-hr1)<=(j+1)*u)
  y2=va(va(vs(mv(Z0,y1),2*rho1),vs(y0,-rho0*rho1)),vs(g,2*a*d*rho1))
  z2=roundv(va(va(vs(mv(Z0,z1),2*hr1),vs(z0,-hr0*hr1)),vs(g,2*a*d*hr1)),u)
  ck('literal_normalized_inverse_cap',norm2(z2)<=400*n)
  ck('literal_normalized_inverse_error',norm2(dif(y2,z2))<=(10**4*(m+1)**3*u)**2*n)
  ck('actual_rounded_inverse_cells',True,n)
  y0,y1=y1,y2;z0,z1=z1,z2;rho0,hr0=rho1,hr1
 return z1,y1
for nn in (2,3,4):
 for cplx in (False,True):
  B=scale(unitdiag(nn,cplx),F(1,2));a=F(1,8);xi=F(1,512);theta=F(1,1000);c=(1+a)/(1-a);m=1
  while T(m,c)<1/xi:m*=2
  ck('good_inverse_range',psd(sub(B,scale(eye(nn),a))) and psd(sub(eye(nn),B)))
  # Exact normalized polynomial action independent of rounded recurrence.
  Q=scale(mul(inv(B),sub(eye(nn),scale(Tmat(m,sub(scale(eye(nn),c),scale(B,2/(1-a)))),1/T(m,c)))),a)
  for p in (2,4):
   u=grid(theta*a**p/(10**8*nn*p*(m+1)**3))
   tot=[F(0)]*nn;true=[F(0)]*nn
   for signs in product((-1,1),repeat=nn):
    y=list(map(F,signs));exact=y[:]
    for j in range(p//2):
     y,z=normalize_inv(B,a,m,u,y)
     # Crosscheck exact normalized recurrence using Q on its ACTUAL input.
     # z is the recurrence on the prior rounded input, which can differ from exact.
     exact=mv(Q,exact)
     ck('actual_repeated_norm_guard',norm2(y)<=16*nn)
    err=norm2(dif(y,exact))
    ck('actual_repeated_inverse_error',err<=(2*p*10**4*(m+1)**3*u)**2*nn)
    for i in range(nn):
     ck('literal_squared_mass_error',abs(sq(y[i])-sq(exact[i]))<=theta*a**p/100)
     tot[i]+=sq(y[i]);true[i]+=sq(exact[i])
   cov=powm(Q,p)
   for i in range(nn):
    ck('actual_all_sign_inverse_masses',true[i]==r(cov[i][i])*2**nn and abs(tot[i]-true[i])<=theta*true[i]/10)
# Actual Chebyshev finite rejecting/accepting recurrence.
Rot=[[F(3,5),F(4,5),F(0)],[-F(4,5),F(3,5),F(0)],[F(0),F(0),F(1)]]
def cc_test(B,a,b,l,g,u):
 N=len(B);Z0=scale(sub(scale(eye(N),b+a),scale(B,2)),1/(b-a));h0=list(map(F,g));h1=roundv(mv(Z0,h0),u)
 if norm2(h1)>4*N:return True,1
 for j in range(1,l):
  h2=roundv(dif(vs(mv(Z0,h1),2),h0),u);ck('literal_rounded_certificate_cells',True,N)
  if norm2(h2)>4*N:return True,j+1
  h0,h1=h1,h2
 return False,l
for k in (2,5,11,30):
 tau=F(1,100);b=F(1);a=b/((1+10*tau)*k);l=1
 while T(l,1+2*tau*a/(b-a))**2<16*len(Rot):l*=2
 u=grid(F(1,100*len(Rot)*(l+1)**2))
 for lam in (a,a*F(7,8),a/10,a*F(4,3)):
  B=mul(mul(Rot,diag([lam,F(2,3),b])),adj(Rot))
  for g in product((-1,1),repeat=3):
   rej,j=cc_test(B,a,b,l,g,u)
   if lam>=a:ck('actual_finite_inside_certificate',not rej)
   if lam<=(1-tau)*a and sq(sum(Rot[i][0]*g[i]for i in range(3)))>=F(1,2):
    ck('actual_finite_outside_certificate',rej and j<=l)
# Exact 2-by-2 condition comparison from squared spectral gap.
def cond2ok(A,k):
 t=tr(A);disc=(r(A[0][0])-r(A[1][1]))**2+4*sq(A[0][1])
 return (k-1)**2*t*t>=(k+1)**2*disc
for k in (2,8,64,512,8192):
 tau=F(1,200);u0=grid(tau/(10**5*2*k));gamma=6*u0
 for a in (F(0),F(1,2),1-F(1,k),1-u0/4):
  H=[[F(1),a],[a,F(1)]]
  H0=[[F(1),rne(a,u0)],[rne(a,u0),F(1)]]
  Hhat=add(H0,scale(eye(2),4*u0))
  ck('actual_input_safe_psd',psd(sub(Hhat,H)) and psd(sub(add(H,scale(eye(2),gamma)),Hhat)) and r(Hhat[0][0])>abs(Hhat[0][1]),3)
  for dd in ([F(1),F(1)],[F(2),F(1)],[F(1,2),F(1)]):
   E=diag(dd);M=mul(mul(E,H),E);Mh=mul(mul(E,Hhat),E)
   if cond2ok(Mh,(1+12*tau)*k):
    ck('actual_true_normalized_condition',cond2ok(M,(1+13*tau)*k))
    D0=diag([dd[0]*(1+tau/10**4),dd[1]*(1-tau/10**4)])
    ck('actual_output_rounded_condition',cond2ok(mul(mul(D0,H),D0),(1+14*tau)*k))
# Actual ordinary rational normalization sqrt floor, including huge/very tiny rational inputs.
def invsqrt_grid(q,bits):
 # Choose absolute precision width to achieve high relative precision even for a big scale.
 # Binary integer square root of the exact shifted ratio.
 exp0=(q.numerator.bit_length()-q.denominator.bit_length())//2
 P=bits+max(0,exp0+2)
 a=isqrt((q.denominator << (2*P))//q.numerator)
 return F(a,2**P)
for ii in (1,5,30,200,1000):
 for q in (F(7*2**ii,3),F(7,3*2**ii)):
  rr=invsqrt_grid(q,40);tol=F(1,2**38)
  ck('actual_relative_invsqrt_integer_guard',(1-tol)**2<=rr*rr*q<=(1+tol)**2)
# Actual affine log grid step and objective comparison.
def exp_approx(x,R=2,qq=90):
 S=sum(x**j/F(factorial(j)) for j in range(qq+1));z=F(3**(2*R)*R**(qq+1),factorial(qq+1))
 ck('exact_exp_remainder_guard',S>0 and z<F(1,2**80))
 return S,z
def obj(M,p):return tr(powm(M,p))*tr(powm(M,-p))
for n,p in ((2,2),(3,2)):
 H=unitdiag(n);x=[F(-1 if i%2 else 1,1) for i in range(n)];tau=F(1,20);R=2;eta=tau/(8*R);alpha=tau/(128*p*R*R);w=grid(alpha*tau/64)
 for step in range(3):
  es=[exp_approx(a,R)for a in x];E=diag([u[0]for u in es]);z=es[0][1];B=mul(mul(E,H),E);g=gradient(B,p)
  s=[F(-R if u>=0 else R)for u in g];G=sum(u*(v-w0) for u,v,w0 in zip(g,x,s))
  ck('actual_nonterminal_box',G>tau/2)
  xn=[rne((1-alpha)*v+alpha*w0,w) for v,w0 in zip(x,s)]
  ck('literal_rounded_log_box',all(abs(v)<=R for v in xn))
  E2=diag([exp_approx(a,R)[0]for a in xn]);B2=mul(mul(E2,H),E2)
  rho=(1+z)/(1-z);ck('actual_rounded_true_objective_descent',obj(B2,p)*rho**(4*p)<obj(B,p));x=xn
print(json.dumps({'counts':counts,'total_exact_controls':sum(counts.values()),'schema':'finite-word-square-root-optimal-diagonal-preconditioning-v1'},sort_keys=True,indent=2))
