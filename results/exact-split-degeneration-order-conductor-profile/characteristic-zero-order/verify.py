#!/usr/bin/env python3
from core import P, inv, mm, mv, ident
from itertools import product, combinations_with_replacement
from math import prod
import json

def downset(maxima):
 return sorted(set(a for b in maxima for a in product(*(range(i+1) for i in b))),key=lambda a:(sum(a),a))
def ev(alpha,beta):
 return prod(prod((3*(beta[i]+1)-3*(j+1))%P for j in range(alpha[i])) for i in range(len(alpha)))%P
def run(maxima,k):
 A=downset(maxima); n=len(A); D=max(map(sum,A)); E=[[ev(a,b) for a in A] for b in A]; Ei=inv(E); assert mm(E,Ei)==ident(n)
 # Actual Newton interpolation supports, homogeneity exponents and polynomial t^D decomposition.
 checks=0; maxerror=0; nonzero=0
 for ids in combinations_with_replacement(range(n),k):
  vv=[prod(E[j][i] for i in ids)%P for j in range(n)]; co=mv(Ei,vv); exp=tuple(sum(A[i][j] for i in ids) for j in range(len(A[0]))); md=max(map(sum,[A[i] for i in ids]));
  const=[0]*n
  for l,a in enumerate(A):
   if co[l]:
    p=sum(exp)-sum(a); assert p>=0 and p<=(k-1)*D; assert all(max(A[i][j] for i in ids)<=a[j]<=exp[j] for j in range(len(a))); nonzero+=1; maxerror=max(maxerror,p)
    if p==0: const[l]=co[l]
   # Explicit normalized sum of polynomial summands: factor powers t^D−|a_l| in inverse column, and t^|a_i| in each input.
   for t in (2,P-1):
    z=sum(Ei[l][j]*pow(t,D-sum(a),P)*prod(E[j][i]*pow(t,sum(A[i]),P)%P for i in ids) for j in range(n))%P
    assert z==co[l]*pow(t,D+sum(exp)-sum(a),P)%P; checks+=1
  assert const==[int(a==exp) for a in A]
 # Nilpotency index of multiplication by sum coordinates.
 X=[[sum(int(tuple(b[j]+int(j==i) for j in range(len(b)))==a) for i in range(len(a)))%P for b in A] for a in A]; Y=ident(n)
 for i in range(D): Y=mm(Y,X)
 assert any(any(row) for row in Y); assert not any(any(row) for row in mm(Y,X))
 return dict(maxima=maxima,k=k,n=n,D=D,strict_error_degree_of_curve=maxerror,nonzero_coefficients=nonzero,polynomial_term_checks=checks)
if __name__=='__main__':
 cases=[run(m,k) for m in [((5,),),((2,2),),((3,0),(1,2),(0,3)),((2,1,1),(0,2,1)),((1,1,1),)] for k in (2,3)]; print(json.dumps(dict(prime=P,cases=cases,total_checks=sum(c['polynomial_term_checks'] for c in cases)),sort_keys=True,indent=2))
