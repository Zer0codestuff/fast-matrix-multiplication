"""Reflect exact small structured cores back from integer sketch certificates."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import gcd,lcm
import json,sys
from classify import classify
P=Path(__file__).parent

def null(A):
 B=[[F(x)for x in r]for r in A];n=len(B[0]);starts=[];i=0
 for j in range(n):
  k=next((k for k in range(i,len(B))if B[k][j]),None)
  if k is None:continue
  B[i],B[k]=B[k],B[i];z=B[i][j];B[i]=[x/z for x in B[i]]
  for k in range(len(B)):
   if k!=i and (z:=B[k][j]):B[k]=[x-z*y for x,y in zip(B[k],B[i])]
  starts.append(j);i+=1
 R=[]
 for j in set(range(n))-set(starts):
  z=[F(int(h==j))for h in range(n)]
  for i,h in enumerate(starts):z[h]=-B[i][j]
  l=lcm(*(q.denominator for q in z));R.append([int(q*l)for q in z])
 return R

def inv(A):
 n=len(A);assert all(len(z)==n for z in A);B=[list(map(F,z))+[F(int(i==j))for j in range(n)] for i,z in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n)if B[j][i]);B[i],B[j]=B[j],B[i];x=B[i][i];B[i]=[z/x for z in B[i]]
  for j in range(n):
   if i!=j and (x:=B[j][i]):B[j]=[z-x*w for z,w in zip(B[j],B[i])]
 D=[z[n:]for z in B];assert all(sum(D[i][j]*A[j][k]for j in range(n))==int(i==k)for i,k in product(range(n),repeat=2))
 return D

def reflect(X,Y):
 a=len(X[0]);L=len(X);m=len(X[0][0]);V=[z for x in X for z in x];K=null([list(t)for t in zip(*V)]);assert len(K)==L*a-m;D=[list(t)for t in zip(*K)];return [D[i*a:i*a+a]for i in range(L)],[null(y)for y in Y]

def material(m,p,a,c,L):
 ru,rv=gcd(m,a),gcd(p,c);m,p,a,c=m//ru,p//rv,a//ru,c//rv
 yes,end,path=classify(m,p,a,c,L);assert yes
 if path:m0,p0,a0,c0=path[-1][1:]
 else:m0,p0,a0,c0=m,p,a,c
 def e(i,n):return [int(j==i)for j in range(n)]
 if m0==a0:
  assert p0==L*c0;X=[[e(j,m0)for j in range(a0)]for i in range(L)];Y=[[e(i*c0+j,p0)for j in range(c0)]for i in range(L)]
 elif p0==c0:
  assert m0==L*a0;X=[[e(i*a0+j,m0)for j in range(a0)]for i in range(L)];Y=[[e(j,p0)for j in range(c0)]for i in range(L)]
 elif (m0,p0,a0,c0,L)==(5,2,2,1,5):
  X=[[e(i,5),e((i+1)%5,5)]for i in range(5)];Y=[[[1,0]],[[0,1]],[[1,0]],[[0,1]],[[1,1]]]
 else:raise ValueError((m0,p0,a0,c0,L))
 for kind,*_ in reversed(path):
  if kind=='row':X,Y=reflect(X,Y)
  else:Y,X=reflect(Y,X)
 assert all(len(x)==a and all(len(z)==m for z in x)for x in X);assert all(len(y)==c and all(len(z)==p for z in y)for y in Y)
 M=[[u*v for u,v in product(x,y)]for i in range(L)for x in X[i]for y in Y[i]];D=inv(M);assert all(z.denominator==1 for row in D for z in row)
 return dict(core=[m,p,a,c],inflate=[ru,rv],calls=L,classification=end,forward_reflections=path,X=X,Y=Y,decoder=[list(map(int,z))for z in D],max_coefficient=max(abs(v)for A in (X,Y)for y in A for z in y for v in z),max_decoder=max(abs(int(z))for row in D for z in row))
if __name__=='__main__':print(json.dumps(material(*map(int,sys.argv[1:])),indent=2))
