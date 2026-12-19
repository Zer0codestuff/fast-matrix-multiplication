"""Saturated integer kernels and paired prefix witnesses over Z[S^-1]."""
from sympy import Matrix,eye,zeros,ZZ,Rational
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp,smith_normal_form
from functools import lru_cache as memo
from math import lcm

def locunit(n,P):
 n=abs(int(n))
 if not n:return False
 for p in P:
    while n%p==0:n//=p
 return n==1

def locscalar(x,P):
 return locunit(x.q,P)

def rows_clear(A):
 return Matrix(A.rows,A.cols,[int(x*lcm(*(v.q for v in A[j,:])))for j in range(A.rows)for x in A[j,:]])

def snf(A,transforms=True):
 M=DomainMatrix.from_Matrix(A).convert_to(ZZ)
 if transforms:
    D,S,T=(X.to_Matrix()for X in smith_normal_decomp(M))
    assert S*A*T==D and abs(S.det())==1 and abs(T.det())==1
    return D,S,T
 return smith_normal_form(M).to_Matrix()

def kernel(A):
 if not A.rows:return eye(A.cols)
 if not A.cols:return zeros(0,0)
 C,S,T=snf(rows_clear(A));r=sum(bool(v)for v in C.diagonal())
 B=T[:,r:];assert A*B==zeros(A.rows,A.cols-r)
 return B

def saturated_span(W):
 if not W.cols:return zeros(W.rows,0)
 if W.cols==W.rows:return eye(W.rows)
 Q=W.T.nullspace();assert len(Q)==W.rows-W.cols
 return kernel(Matrix.hstack(*Q).T)

@memo(None)
def calculate(mat,n,m,P):
 if not n or not m:return 0
 Q=Matrix(n,m,mat)
 assert all(x.q==1 for x in Q)
 D=snf(Q,False)
 return sum(locunit(x,P)for x in D.diagonal())

def units(A,P):
 return calculate(tuple(A),A.rows,A.cols,P)

def witness(seq,Li,Ri,rs,q,P):
 X=Matrix(q,0,[]);Y=Matrix(q,0,[])
 for (a,b),r in zip(seq,rs,strict=True):
    L=Li[a];R=Ri[b];g=r-X.cols
    if X.cols:
      LA=L*kernel(Y.T*L)
      RA=R*kernel(X.T*R)
    else:LA=L;RA=R
    B=LA.T*RA;assert all(a.q==1 for a in B)
    D,S,T=snf(B);I=[i for i,v in enumerate(D.diagonal())if locunit(v,P)][:g];assert len(I)==g
    XL=LA*S.T;YR=RA*T
    X=Matrix.hstack(X,XL[:,I]);Y=Matrix.hstack(Y,*(YR[:,i]/D[i,i]for i in I))
    assert X.T*Y==eye(r)
 H=Matrix.hstack(Y,kernel(X.T));assert locunit(H.det().p,P) and locscalar(H.det(),P)
 assert all(locscalar(v,P)for v in H) and all(locscalar(v,P)for v in H.inv())
 return H

def selftest():
 E=eye(2)
 L=Matrix([[1],[0]]);R=Matrix([[2],[1]])
 assert units(L.T*R,())==0 and units(L.T*R,(3,))==0 and units(L.T*R,(2,))==1
 H=witness(((0,0),),(L,),(R,),(1,),2,(2,));assert H==Matrix([[1,0],[Rational(1,2),1]])
 W=Matrix([[-1,-1],[2,0],[0,2]])
 A=saturated_span(W)
 assert all(x.q==1 for x in A.gauss_jordan_solve(Matrix([-1,1,1]))[0])
if __name__=='__main__':selftest()
