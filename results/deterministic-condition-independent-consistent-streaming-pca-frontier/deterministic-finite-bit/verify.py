from fractions import Fraction as F
from random import Random
from math import comb
import json
import sympy as s
r=Random(1821);N={}
def ck(k,b):
  assert b,k
  N[k]=N.get(k,0)+1
def mat(n,m):
  return s.Matrix(n,m,[r.randint(-3,4) for i in range(n*m)])
def simp(A):return A.applyfunc(s.cancel)
def inertia(A):
  B=simp(A);ans=[0,0,0]
  while B.rows:
    n=B.rows;i=next((i for i in range(n) if B[i,i]),None)
    if i is not None:
      a=B[i,i];ans[0 if a>0 else 1]+=1;I=[j for j in range(n) if j!=i]
      B=simp(B.extract(I,I)-B.extract(I,[i])*B.extract([i],I)/a)
    else:
      pair=next(((i,j) for i in range(n) for j in range(i+1,n) if B[i,j]),None)
      if pair is None:ans[2]+=n;break
      ans[0]+=1;ans[1]+=1;I=[i for i in range(n) if i not in pair]
      B=simp(B.extract(I,I)-B.extract(I,pair)*B.extract(pair,pair).inv()*B.extract(pair,I))
  return ans
for d in range(3,6):
 for t in range(4):
  X=mat(d,d-1)
  while X.rank()!=d-1:X=mat(d,d-1)
  G=X.T*X+s.eye(d-1);C=X*G.inv()*X.T
  # actual old span consists of first d-2 columns of current X.
  X0=X[:,:d-2];A=X0.T*X0
  W=mat(d,1)
  while X0.T*W==s.zeros(d-2,1):W=mat(d,1)
  D=X0.T*W;K=A.row_join(D).col_join(D.T.row_join(s.zeros(1,1)))
  S=X0*A.inv()*X0.T;V=S*W;Q=V*(V.T*V).inv()*V.T
  Xl=X0.row_join(s.zeros(d,1));P=Xl*K.inv()*Xl.T
  ck('actual_saddle_projector',simp(P-S+Q)==s.zeros(d) and simp(P*P-P)==s.zeros(d))
  a=s.Rational(1,7);Z=X.row_join(Xl);G1=s.diag(G,K/a)
  M=simp(C+a*P)
  ck('literal_saddle_proximal_factor',simp(Z*G1.inv()*Z.T-M)==s.zeros(d))
  for x in (s.Rational(1,5),s.Rational(4,3)):
    pos=inertia(-G1+Z.T*Z/x)[0]-inertia(-G1)[0]
    ck('actual_saddle_inertia',pos==inertia(M-x*s.eye(d))[0])
  for z in (s.Rational(1,7)+s.I*s.Rational(3,8), -s.Rational(2,3)+s.I*s.Rational(1,16)):
    R=s.eye(d)/z-Z*(G1+Z.T*Z/z).inv()*Z.T/z**2
    ck('actual_complex_resolvent',simp((M+z*s.eye(d))*R)==s.eye(d))
for j in range(26):
 c=sum(comb(j,l)*F(9,4)**(j-l)*(-1)**l*F(2**(2*l+1)-1,2*l+1) for l in range(j+1))
 ck('literal_interval_coefficient_bound',abs(c)<=F(7,4)**j)
for x in [F(-13,8),F(-1,8),F(1,8),F(7,3)]:
 for ss in [F(1,8),F(1),F(8)]:
  den=x*x+F(9,4)*ss*ss;rr=ss*ss/den;u=ss*x/den
  ck('bounded_resolvent_recurrence',0<rr<=F(4,9) and abs(u)<=F(1,3))
  for v in [F(1),F(9,8),F(3,2),F(2)]:
   z=(F(9,4)-v*v)*rr;ck('actual_geometric_ratio',abs(z)<=F(7,9))
   approx=u*sum(z**j for j in range(24));truth=ss*x/(x*x+(ss*v)**2)
   ck('literal_pointwise_resolvent_relative_error',abs(approx-truth)<=F(7,9)**24*abs(truth))
# Reprojection whole frame: literal normalized Gram conditioning and
# exact retained rank, repeated with dyadic perturbation.
for d in range(3,7):
 R=mat(d,d-1)
 while R.rank()!=d-1:R=mat(d,d-1)
 J=R*(R.T*R).inv()*R.T
 U=s.zeros(d,0)
 for j in range(d-1):
   PU=U*(U.T*U).inv()*U.T if j else s.zeros(d)
   A=(s.eye(d)-PU)*J
   z=max([A[:,i] for i in range(d)],key=lambda x:(x.T*x)[0])
   ck('actual_coordinate_extension', (z.T*z)[0]>=s.Rational(1,d))
   # literal whole-bank reprojection of mildly contaminated frame
   W=U.row_join(z);W=W+mat(d,j+1)/2**30
   W=J*W
   ck('physical_whole_frame_reprojection',W.rank()==j+1 and simp(J*W-W)==s.zeros(d,j+1))
   U=W
print(json.dumps(dict(sorted(N.items())),indent=2,sort_keys=True))
