#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
from math import comb,isqrt
import json
rng=Random(202612241224)
C={}
def hit(s,n=1):C[s]=C.get(s,0)+n
def matmul(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def norm2(a):return sum(x*x for row in a for x in row)
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def transpose(a):return list(map(list,zip(*a)))
def sub(a,b):return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scalar(a,t):return [[t*x for x in r] for r in a]
# Centered Gaussian fourth moments via the three pairings, exact product norm moments.
def wick4(i,j,k,l):return int(i==j and k==l)+int(i==k and j==l)+int(i==l and j==k)
for n in range(1,6):
 for _ in range(25):
  A=[[rng.randrange(-3,4) for j in range(n)] for i in range(3)]
  B=[[rng.randrange(-3,4) for j in range(4)] for i in range(n)]
  P=matmul(transpose(A),A);Q=matmul(B,transpose(B));ab=matmul(A,B)
  moment=sum(P[i][j]*Q[k][l]*wick4(i,j,k,l) for i,j,k,l in product(range(n),repeat=4))
  assert moment==norm2(A)*norm2(B)+2*norm2(ab);hit('gaussian_fourth')
  # sphere fourth moment is Gaussian fourth divided by n(n+2).
  assert F(moment,n*(n+2))<=F(3*norm2(A)*norm2(B),n*(n+2));hit('sphere_bound')
  assert moment-norm2(ab)==norm2(A)*norm2(B)+norm2(ab);hit('sketch_variance')
# literal repeated-inner embedding.
for n,e,w,b0 in [(3,1,2,4),(4,2,3,7),(5,3,1,2),(2,2,5,0)]:
 for _ in range(45):
  X=[[F(rng.randrange(-4,5),3) for j in range(e)] for i in range(n)]
  Y=[[F(rng.randrange(-4,5),3) for j in range(n)] for i in range(e)]
  lam=F(1,5);lft=rng.randrange(6)
  A=[[lam*x for x in row for _ in range(w)]+[1]*(b0+lft) for row in X]
  B=[ [lam*y for y in row] for row in Y for _ in range(w)]+[[1]*n for _ in range(b0)]+[[(-1)**t]*n for t in range(lft)]
  result=matmul(A,B);exp=[[b0+lft%2+w*lam*lam*x for x in row] for row in matmul(X,Y)]
  assert result==exp;hit('literal_embedding',n*n)
# H_i,j exact Fisher/energy identity, test rational orthogonal projector inequalities.
for n,e in [(2,1),(3,2),(4,2),(4,3)]:
 d=2*n*e;H=[]
 for i,j in product(range(n),repeat=2):
  h=[[F(0) for _ in range(d)] for _ in range(d)]
  for s in range(e):
   x=i*e+s;y=n*e+s*n+j;h[x][y]=h[y][x]=F(1,2)
  H.append(h)
 assert sum(map(norm2,H))==F(n*n*e,2)
 S=[[F(0) for _ in range(d)] for _ in range(d)]
 for h in H:S=add(S,matmul(h,h))
 assert S==scalar(eye(d),F(n,4));hit('hessian_identity',d*d)
 for hcap in range(0,n*e//2+1):
  for _ in range(5):
   v=[rng.randrange(-4,5) for i in range(d)];sq=sum(x*x for x in v) or 1
   M=sub(eye(d),[[F(2*x*y,sq) for y in v] for x in v]);assert matmul(M,M)==eye(d)
   Q=matmul(transpose(M),matmul([[F(i==j and i<hcap) for j in range(d)] for i in range(d)],M));P=sub(eye(d),Q)
   assert tr(Q)==hcap and matmul(P,P)==P
   energy=sum(norm2(matmul(P,matmul(h,P))) for h in H)
   assert energy>=F(n*(n*e-hcap),2);hit('projected_energy')
# determinant cancellation for arbitrarily ill-conditioned lower-triangular normal matrix.
for e in range(1,10):
 for _ in range(100):
  diag=[F(2)**rng.randrange(-90,91) for i in range(e)]
  R=[[diag[i] if i==j else F(rng.randrange(-5,6))*F(2)**rng.randrange(-30,31) if j<i else F(0) for j in range(e)] for i in range(e)]
  det=F(1)
  for x in diag:det*=x
  delta=F(2)**rng.randrange(-80,1);tau=F(rng.randrange(1,8),17);d0=rng.randrange(e+1)
  # compare squared volumes of the product of intervals and a rectangular output bound under R^-1.
  vol=F(1);want=F(1)
  for i in range(e):
   if i<d0:vol*=2*delta*tau*R[i][i];want*=2*delta*tau
   else:vol*=delta*R[i][i];want*=delta
  assert vol/det==want;hit('triangular_volume')
# Bartlett negative moment bound, exact rational product.
for n in range(1,31):
 k=8*n;val=F(1)
 for i in range(1,n+1):
  nu=k-i+1
  for j in range(1,n+1):val*=F(k,nu-2*j)
 assert val<=F(2)**(n*n);hit('wishart_negative_moment')
# Check affine-pivot cancellation literally and stochastic endpoint rounding.
for n in range(1,7):
 for k in (n,2*n,4*n):
  for _ in range(10):
   U=[[F(rng.randrange(-3,4),7) for _ in range(k)] for i in range(n)]
   V=[[F(rng.randrange(-3,4),5) for j in range(n)] for _ in range(k)]
   Z=[[F(rng.randrange(-5,6),11) for _ in range(n)] for i in range(n)]
   delta=F(1,1<<rng.randrange(2,20));left=sub(scalar(Z,delta),matmul(U,V));A=[r+s for r,s in zip(left,U)];B=eye(n)+V
   assert matmul(A,B)==scalar(Z,delta);hit('pivot_chart',n*n)
for a,b in product(range(-7,8),repeat=2):
 if a>=b:continue
 for j in range(21):
  x=F(a)+F(j,20)*(b-a);t=(x-a)/(b-a)
  assert (1-t)*a+t*b==x
  var=(1-t)*(F(a)-x)**2+t*(F(b)-x)**2
  assert 0<=var<=F((b-a)**2,4);hit('unbiased_interval')
# Geometric truncation: compare alphabet-tree union to dyadic CW tail without large powers.
for q,p in product((1,2,5,10,20,100,1000),(1,2,4,8,16,64,127)):
 R=64*(q+1)*(p+(q+2).bit_length()+(p+2).bit_length()+1)
 # alphabet <= 16(R+1)2^p; R/2 exponent more than tree log size plus fixed slack.
 assert R//2>(q+1)*(p+4+(R+1).bit_length())+20;hit('truncation_union')
print(json.dumps(C,sort_keys=True,indent=2))
