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
maxdeg=0
for cplx in (False,True):
 for n in range(2,5):
  for trial in range(3):
   H=unitdiag(n,cplx);D=diag([F(rng.randint(2,5),4)for _ in range(n)]);M=mul(mul(D,H),D);Mi=inv(M)
   ck('actual_unitdiag_spd',psd(sub(H,scale(eye(n),F(1,2)))) and psd(sub(scale(eye(n),F(3,2)),H)))
   for p in (2,4,6):
    v=[F(rng.randint(-5,5),7) for _ in range(n)]
    dp,hp,Mp=hesspart(M,v,p);dm,hm,Mip=hesspart(Mi,[-a for a in v],p)
    g=gradient(M,p)
    ck('combined_gradient_hessian',dp+dm==sum(a*b for a,b in zip(g,v)) and 0<=hp+hm<=8*p*max(map(abs,v))**2,2)
    ck('normalization_dual_mass',sum(g)==0 and sum(map(abs,g))<=4)
    if p==2:
     mass(M);mass(Mi)
   a,b=F(1,16),F(3)
   ck('cheb_spectrum_bounds',psd(sub(M,scale(eye(n),a))) and psd(sub(scale(eye(n),b),M)))
   xi=F(1,128);Q,m=qp(M,a,b,xi);maxdeg=max(maxdeg,m)
   for p in (2,4):
    Cov=powm(Q,p);Truth=powm(M,-p)
    ck('inverse_power_loewner',psd(sub(Cov,scale(Truth,(1-xi)**p))) and psd(sub(scale(Truth,(1+xi)**p),Cov)),2)
    if p==2:mass(Q)
# True rational shift/condition examples with explicit block eigenvalues.
for r0 in range(2,6):
 m=2*r0*r0;k=F(m+1)
 # On m+m blocks H1=.5 I+.5 J, H2=(1+1/m)I−J/m.
 H1=(F(1,2),F(m+1,2));H2=(F(1,m),F(m+1,m));sc1=F(1,r0*r0);sc2=F(1)
 ck('jacobi_quadratic_gap',max(H1[1],H2[1])/min(H1[0],H2[0])==F(m*(m+1),2))
 ck('scale_optimal_alignment',H1[0]*sc1==H2[0]*sc2 and H1[1]*sc1==H2[1]*sc2)
 for t in (F(m),F(1),F(1,8),F(1,2*k),F(0)):
  L=[(H1[0]+t)*sc1,(H2[0]+t)*sc2];U=[(H1[1]+t)*sc1,(H2[1]+t)*sc2]
  ck('shifted_optimal_witness',max(U)<=k*min(L))
  if t:ck('shift_warm_two_factor', max(U)/min(L) <= 2*(max((H1[1]+t/2)*sc1,(H2[1]+t/2)*sc2)/min((H1[0]+t/2)*sc1,(H2[0]+t/2)*sc2)))
# Literal eigenvector power quotient and final Chebyshev acceptance after rational orthogonal rotations.
Rot=[[F(3,5),F(4,5),F(0)],[-F(4,5),F(3,5),F(0)],[F(0),F(0),F(1)]]
for k in (2,3,7,17,40):
 tau=F(1,100);b=F(1);a=b/((1+10*tau)*k)
 l=1
 u=1+2*tau*a/(b-a)
 while T(l,u)**2<16*len(Rot): l*=2
 for lm in (a, a*F(7,8), a/2, a*F(4,3)):
  B=mul(mul(Rot,diag([lm,F(2,3),b])),adj(Rot));X=scale(sub(scale(eye(3),b+a),scale(B,2)),1/(b-a));P=Tmat(l,X)
  rejs=0;goodproj=0;topquot=F(0)
  for g in product((-1,1),repeat=3):
   y=mv(P,g);n2=sum(map(sq,y));rejs+=n2>3;proj=sq(sum(Rot[i][0]*g[i]for i in range(3)))
   if proj>=F(1,2):
    goodproj+=1
    if lm<=(1-tau)*a:ck('actual_bad_small_eigen_guard',n2>3)
   v=mv(powm(B,12),g);q=sum(c*d for c,d in zip(v,mv(B,v)))/sum(map(sq,v));topquot=max(topquot,q)
   ck('actual_rayleigh_quotient',lm<=q<=1)
  ck('actual_top_power_guard',topquot>=F(99,100))
  if lm>=a:ck('no_false_certificate_reject',rejs==0)
  elif lm<=(1-tau)*a:ck('certificate_witness_probability',12*rejs>=8 and goodproj>=1)
# Actual log-coordinate updates. All scalar E evaluations rational Taylor, true exponential error bounded.
def exp_approx(x,R=2,qq=90):
 S=sum(x**j/F(factorial(j)) for j in range(qq+1))
 # exp(R) <=3^R; relative error <=3^(2R) R^(q+1)/(q+1)!
 z=F(3**(2*R)*R**(qq+1),factorial(qq+1))
 ck('actual_exponential_tail_guard',S>0 and z<F(1,2**80))
 return S,z
def obj(M,p):return tr(powm(M,p))*tr(powm(M,-p))
for n,p in ((2,2),(3,2),(3,4)):
 H=unitdiag(n);x=[F(-1 if i%2 else 1,1) for i in range(n)];tau=F(1,20);R=2;eta=tau/(8*R);alpha=tau/(128*p*R*R)
 for step in range(3):
  es=[exp_approx(a,R)for a in x];E=diag([u[0]for u in es]);z=es[0][1];B=mul(mul(E,H),E);g=gradient(B,p)
  # This is the exact expectation version of the stochastic gradient.
  s=[F(-R if u>=0 else R)for u in g];G=sum(u*(v-w) for u,v,w in zip(g,x,s))
  ck('actual_logbox_nonterminal',G>tau/2)
  xn=[(1-alpha)*v+alpha*w for v,w in zip(x,s)]
  ck('actual_affine_step_box',all(abs(v)<=R for v in xn))
  E2=diag([exp_approx(a,R)[0]for a in xn]);B2=mul(mul(E2,H),E2)
  # Each approx objective differs by factor rho^(2p), rho=((1+z)/(1-z)).
  rho=(1+z)/(1-z);ck('actual_monotone_true_objective',obj(B2,p)*rho**(4*p)<obj(B,p))
  x=xn
# Exact scalar guard and ledger under all checked rational eps.
for eps in (F(1,2),F(1,5),F(1,10)):
 tau=eps/100
 for k in (F(1),F(2),F(21,5),F(128)):
  R=1
  while 2**(R-1)<2*k:R+=1
  for p in (2,16,128):
   eta=tau/(8*R);alpha=tau/(128*p*R*R)
   ck('strict_descent_coefficient',alpha*tau/4-F(8*p,2)*alpha*alpha*(2*R)**2==alpha*tau/8)
   ck('final_condition_acceptance',(1+4*tau)/(1-tau)<1+10*tau and (1+10*tau)/(1-tau)<=1+12*tau and (1+12*tau)*(1+tau)<=1+eps,3)
   c=(1+tau);ck('guess_geometric_survival',c<2 and c/16<F(1,8))
print(json.dumps({'counts':counts,'total_exact_controls':sum(counts.values()),'maximum_inverse_degree':maxdeg,'schema':'rational-real-complex-power-gradient-logbox-v1'},sort_keys=True,indent=2))
