"""Complete rational common-direction solve for three bilinear equations in any finite dimensions.

The divisorial rank-drop locus of two linear rows consists of rational
hyperplanes and irreducible determinantal quadrics. Isolated residual
zeros outside the gcd cannot create solutions (Cramer denominators).
"""
from itertools import combinations
from flint import fmpq_mat,fmpq
from sympy import symbols,Poly,QQ,expand
from F40_cross_group_rank_substitution import cols,null,try_column
from F179_binary_general_receiver_solver import solve_binary
from F98_exceptional_receiver_cancel import E
def simplex(n,k):
 if not n:
    yield ();return
 for a in range(k+1):
    for w in simplex(n-1,k-a):yield (a,*w)

def linear_chart(B,k,test):
 if not B.ncols():return None
 for u in simplex(B.ncols()-1,k):
    x=B*fmpq_mat([[1],*[[v]for v in u]]);z=test(x)
    if z is not None:return z
 return None

def sym(a):return QQ(str(a))
def F(a):return fmpq(str(a))
def solve_three(P,b):
 d=P[0].ncols();s=P[0].nrows();m=len(P);assert 0<d and m==3 and any(b)
 if d<=2:return solve_binary(P,b)
 c=fmpq_mat([[x]for x in b])
 def decode(x):
   if not any(x.entries()):return None
   A=fmpq_mat([(M*x).entries()for M in P]);z=try_column(A,c)
   if z is None:return None
   y=fmpq_mat(s,1)
   for i,w in z:y[i,0]=w
   assert A*y==c
   return x,y
 W=symbols('q:'+str(d))
 # Multivariate polynomials of total degree<=3 are determined on the integer simplex.
 z=linear_chart(E(d),3,decode)
 if z is not None:return z
 u0=next(i for i,v in enumerate(b)if v)
 L=[b[u0]*P[i]-b[i]*P[u0]for i in range(3)if i!=u0];T=fmpq_mat(L[0].tolist()+L[1].tolist());K=null(T)
 for i in range(K.ncols()):
   z=decode(cols(K,[i]))
   if z is not None:return z
 # No rank-zero point and no successful open rank-two case: inspect rank-one locus.
 R=[[sum(sym(a)*x for a,x in zip(A,W,strict=True))for A in S.tolist()]for S in L];Q=[];pick=None
 for i,j in combinations(range(s),2):
   M=expand(R[0][i]*R[1][j]-R[0][j]*R[1][i])
   if not M:continue
   Q.append(Poly(M,*W,domain=QQ))
   if pick is None:pick=(i,j)
 if not Q:
   # Rank<=1 everywhere. A successful rank-one point gives a nonzero quadratic
   # augmented minor, already detected by the grid (or a rank-zero point).
   return None
 G=Q[0]
 for z in Q[1:]:G=G.gcd(z)
 for J,power in G.factor_list()[1]:
    f=J.as_expr()
    if J.total_degree()==1:
       Z=null(fmpq_mat([[F(f.coeff(a))for a in W]]));assert Z.ncols()==d-1
       z=linear_chart(Z,2,decode)
       if z is not None:return z
    else:
       assert J.total_degree()==2
       C=fmpq_mat([[F(f.coeff(a).coeff(b0) if a!=b0 else 2*f.coeff(a,2))for b0 in W]for a in W]);rad=null(C)
       if C.rank()==2:
          z=linear_chart(rad,2,decode)
          if z is not None:return z
          continue # irreducible rank-two homogeneous quadric: all rational points are radical.
       i,j=pick;Z=null(fmpq_mat([[F(R[0][i].coeff(a))for a in W],[F(R[0][j].coeff(a))for a in W]]));assert Z.ncols()>=d-2
       p=next(cols(Z,[j])for j in range(Z.ncols())if any((C*cols(Z,[j])).entries()))
       assert (p.transpose()*C*p)[0,0]==0
       z=decode(p)
       if z is not None:return z
       j=next(j for j,x in enumerate(p.entries())if x);D=cols(E(d),[i for i in range(d)if i!=j])
       # Rational secants through p give a dense open part of the quadric. An augmented
       # minor that survives this quadratic parametrization has degree at most four.
       def param(v):
          x=p*((v.transpose()*C*v)[0,0]/2)-v*(p.transpose()*C*v)[0,0]
          return decode(x)
       z=linear_chart(D,4,param)
       if z is not None:return z
 # With generic rank(D)=2 and no successful rank-two point, a0 lies in its
 # rational row span. Cramer's rule makes each reduced denominator divide
 # every nonzero 2x2 minor, hence their gcd. There are no exceptional
 # solutions away from G=0, including isolated common zeros of the minors.
 return None

def toy():
 P=[fmpq_mat([[1,0,0],[0,0,1],[0,0,0]]),fmpq_mat([[0,1,0],[0,0,0],[0,0,0]]),fmpq_mat([[0,0,0],[0,1,0],[0,0,0]])];c=[1,0,0]
 a=solve_three(P,c);assert a
 assert solve_three([P[0],P[0],P[2]],c) is None
 # Nontrivial exceptional rank-one locus x*y = z^2; no full-rank affine sample
 # has conservation solvable because all images lie in a two-dimensional receiver space.
 P=[fmpq_mat([[0,0,1],[1,0,0]]),fmpq_mat([[1,0,0],[0,0,1]]),fmpq_mat([[0,0,1],[0,1,0]])]
 a=solve_three(P,[1,0,0]);assert a is not None
 x,y=a;assert [(y.transpose()*T*x)[0,0]for T in P]==[1,0,0]
def hard_paths():
  # Irreducible determinant xy-11z²; the successful affine point has y>3,
  # so the bounded generic probe deliberately misses it.
  P=[fmpq_mat([[0,0,1],[0,0,0]]),fmpq_mat([[1,0,0],[0,0,1]]),fmpq_mat([[0,0,11],[0,1,0]])];c=[1,0,0]
  z=solve_three(P,c);assert z is not None
  x,y=z;assert [(y.transpose()*T*x)[0,0]for T in P]==c
  print('irreducible determinantal conic',x.entries(),y.entries(),flush=True)
  # A missed-grid but linear exceptional direction x=1,y=4.
  P=[fmpq_mat([[0,0,0],[1,0,0]]),fmpq_mat([[1,0,0],[0,0,0]]),fmpq_mat([[0,0,0],[-4,1,0]])];c=[1,0,0]
  z=solve_three(P,c);assert z is not None
  x,y=z;assert [(y.transpose()*T*x)[0,0]for T in P]==c and x[1,0]==4*x[0,0]
  print('linear exceptional locus',x.entries(),y.entries(),flush=True)
  # Gcd-one minors with isolated rank-drop points cannot create a solution.
  P=[fmpq_mat([[1,0,0],[0,1,0],[0,0,0]]),fmpq_mat([[1,0,0],[0,1,0],[0,0,0]]),fmpq_mat([[0,0,0],[0,0,1],[-4,1,0]])]
  assert solve_three(P,[1,0,0]) is None
  print('isolated rank drops excluded by Cramer gcd',flush=True)
def outer_dims():
    # 4-var determinant x0*x1 - 11*x2*x3 with no open rank-two success.
    # x2*x3 term drives an explicit successful point outside some seed samples.
    P=[fmpq_mat([[1,0,0,1],[0,0,1,0]]),fmpq_mat([[1,0,0,0],[0,0,1,0]]),fmpq_mat([[0,0,0,11],[0,1,0,0]])];c=[1,0,0]
    z=solve_three(P,c);assert z is not None
    x,y=z;assert [(y.transpose()*T*x)[0,0]for T in P]==c
    assert x[2,0]!=0 and x[3,0]!=0
    print('four-dimensional determinantal quadric',x.entries(),y.entries(),flush=True)
def randomized():
 import random
 R=random.Random(741616)
 for i in range(120):
    d=R.randint(1,6);s=R.randint(1,6);P=[fmpq_mat([[R.randint(-3,3)for b in range(d)]for a in range(s)])for k in range(3)]
    x=fmpq_mat([[R.randint(-4,4)]for k in range(d)]);y=fmpq_mat([[R.randint(-4,4)]for k in range(s)]);c=[(y.transpose()*T*x)[0,0]for T in P]
    if not any(c):continue
    q=solve_three(P,c);assert q is not None
    x,y=q;assert [(y.transpose()*T*x)[0,0]for T in P]==c
 print('random exact targets replayed',120,flush=True)
if __name__=='__main__':toy();hard_paths();outer_dims();randomized()
