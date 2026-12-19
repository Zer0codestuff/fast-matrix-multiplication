"""Integer core witness for the strongest selected nonsaturated portfolio row."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json,sys
from general import decide
from construct import reflect

def produce():
 # Core of target 62×45; common inflations (2,9).
 m,p,a,c,L=31,5,13,3,4;ok,terminal,path=decide(m,p,a,c,L);assert ok and terminal=='whole columns'
 _,m0,p0,a0,c0,_=path[-1];assert (m0,p0,a0,c0)==(11,1,3,1)
 X=[[[int((i*a0+j)%m0==k)for k in range(m0)]for j in range(a0)]for i in range(L)];Y=[[[1]]for _ in range(L)]
 for mode,*args in reversed(path):
  if mode=='row':X,Y=reflect(X,Y)
  else:Y,X=reflect(Y,X)
 assert all(len(U)==a and all(len(z)==m for z in U)for U in X);assert all(len(U)==c and all(len(z)==p for z in U)for U in Y)
 M=[[u*v for u,v in product(x,y)]for i in range(L)for x in X[i]for y in Y[i]];N=m*p;K=len(M);assert K==156 and N==155
 A=[[Q(x)for x in z]+[Q(int(i==j))for j in range(K)]for i,z in enumerate(M)]
 for j in range(N):
  i=next(i for i in range(j,K)if A[i][j]);A[i],A[j]=A[j],A[i];v=A[j][j];A[j]=[x/v for x in A[j]]
  for i in range(K):
   if i!=j and (v:=A[i][j]):A[i]=[x-v*y for x,y in zip(A[i],A[j])]
 D=[z[N:]for z in A[:N]];assert all(sum(D[i][j]*M[j][k]for j in range(K))==int(i==k)for i,k in product(range(N),repeat=2));assert all(z.denominator==1 for row in D for z in row)
 return dict(core=[m,p,a,c],inflate=[2,9],calls=L,X=X,Y=Y,decoder=[list(map(int,z))for z in D],forward_reflections=path,unused_measurements=[j for j in range(K)if not any(z[j]for z in D)])
if __name__=='__main__':print(json.dumps(produce(),separators=(',',':')))
