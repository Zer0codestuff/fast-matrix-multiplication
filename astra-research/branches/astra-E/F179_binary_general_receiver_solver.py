"""Exact simultaneous bilinear normalizations with binary common-half direction and arbitrary receiver nullity."""
from flint import fmpq_mat,fmpq
from sympy import symbols,Poly,QQ,interpolate
from F40_cross_group_rank_substitution import cols,rows,ys,try_column
from F98_exceptional_receiver_cancel import E
from itertools import product

def solve_binary(P,b):
 d=P[0].ncols();s=P[0].nrows();m=len(P);assert 0<d<=2
 c=fmpq_mat([[x]for x in b])
 def sync(x):return fmpq_mat([(M*x).entries()for M in P])
 def decode(A,x):
   z=try_column(A,c)
   if z is None:return None
   y=fmpq_mat(s,1)
   for i,w in z:y[i,0]=w
   assert A*y==c
   return x,y
 if d==1:
   x=E(1);return decode(sync(x),x)
 x=fmpq_mat([[0],[1]]);z=decode(sync(x),x)
 if z is not None:return z
 A=[];AA=[]
 for i in range(m+1):
   x=fmpq_mat([[1],[i]]);B=sync(x);D=fmpq_mat([u+v for u,v in zip(B.tolist(),c.tolist(),strict=True)])
   z=decode(B,x)
   if z is not None:return z
   A.append(B.rank());AA.append(D.rank())
 q=max(A);q1=max(AA)
 # Every (q or q1)-minor has degree <=m; hence these maxima are generic ranks.
 if q1==q:
   raise AssertionError('at a sample with rank q, the augmented rank is <=q and the solve above must succeed')
 assert q1==q+1
 i=AA.index(q1);X0=fmpq_mat([[1],[i]]);B=sync(X0);D=fmpq_mat([u+v for u,v in zip(B.tolist(),c.tolist(),strict=True)])
 C0=ys(D);R0=ys(cols(D,C0).transpose());assert len(C0)==len(R0)==q1
 def minor(t):
   B=sync(fmpq_mat([[1],[t]]));D=fmpq_mat([u+v for u,v in zip(B.tolist(),c.tolist(),strict=True)])
   return rows(cols(D,C0),R0).det()
 t=symbols('q');f=Poly(interpolate([(i,QQ(str(minor(i))))for i in range(q1+1)],t),t,domain=QQ);assert not f.is_zero
 for z0 in f.ground_roots():
   x=fmpq_mat([[1],[str(z0)]]);z=decode(sync(x),x)
   if z is not None:return z
 return None

def sample_generic(P,b):
 d=P[0].ncols();s=P[0].nrows();m=len(P)
 if d<=2:return solve_binary(P,b)
 c=fmpq_mat([[x]for x in b])
 for z in product(range(m+1),repeat=d-1):
   x=fmpq_mat([[1],*[[v]for v in z]]);A=fmpq_mat([(M*x).entries()for M in P]);v=try_column(A,c)
   if v is not None:
      y=fmpq_mat(s,1)
      for i,w in v:y[i,0]=w
      assert A*y==c;return x,y
 return None # exceptional higher-dimensional loci are not fully solved

def toy():
 P=[fmpq_mat([[1,0],[0,1],[0,0],[0,0]]),fmpq_mat([[0,1],[1,0],[0,0],[0,0]]),fmpq_mat([[0,0],[0,0],[1,1],[0,0]])];c=[1,-1,-1]
 x,y=solve_binary(P,c);assert [(y.transpose()*T*x)[0,0]for T in P]==c
 assert solve_binary([P[0],P[0],P[2]],c) is None
if __name__=='__main__':toy()
