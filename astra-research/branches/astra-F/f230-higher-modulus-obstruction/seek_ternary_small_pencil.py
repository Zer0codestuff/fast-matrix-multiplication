#!/usr/bin/env python3
"""Find a ternary 2×3×3 pencil with rank 3 mod4 and 4 mod8."""
import random,json
from pathlib import Path
from itertools import product
from fractions import Fraction as F
P=Path(__file__).parent
rng=random.Random(2315)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mm(X,Y):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Y)] for row in X]
def minus(X,Y):return [[x-y for x,y in zip(a,b)]for a,b in zip(X,Y)]
def mod(M,n):return [[x%n for x in r]for r in M]
def inv(M,mod=None):
 n=len(M);L=[list(x)+[F(y) if mod is None else y for y in z] for x,z in zip(M,eye(n))]
 for i in range(n):
  j=next((k for k in range(i,n) if (L[k][i] if mod is None else L[k][i]&1)),None)
  if j is None:return
  L[i],L[j]=L[j],L[i]
  w=(F(1)/L[i][i] if mod is None else pow(L[i][i],-1,mod))
  L[i]=[x*w if mod is None else x*w%mod for x in L[i]]
  for j in range(n):
   if j==i:continue
   w=L[j][i];L[j]=[x-w*y if mod is None else (x-w*y)%mod for x,y in zip(L[j],L[i])]
 return [r[n:] for r in L]
def diag_cluster(M):
 D=mod(M,2);E=[]
 for g in range(2):
  F=[]
  for u in range(1,8):
   w=[[u>>i&1] for i in range(3)]
   if mod(mm(D,w),2)!=mod([[g*x[0]] for x in w],2):continue
   s=0
   for v in range(1<<len(F)):
    y=0
    for i,z in enumerate(F):
     if v>>i&1:y^=z
    s|=(y==u)
   if not s:F.append(u)
  E.append(F)
 if sorted(map(len,E))!=[1,2]:return
 if len(E[0])==1:E.reverse()
 P=[[u>>i&1 for u in E[0]+E[1]]for i in range(3)]
 M=mod(mm(mm(inv(P,8),M),P),8)
 for k in (1,2):
  Q=eye(3)
  for i in range(3):
   for j in range(3):
    if (i<2)!=(j<2):Q[i][j]=(M[i][j]>>k&1)<<k
  M=mod(mm(mm(inv(Q,8),M),Q),8);P=mod(mm(P,Q),8)
 assert all(M[i][j]==0 for i in range(3) for j in range(3) if (i<2)!=(j<2))
 Q=[r[:2]for r in M[:2]]
 if Q[0][1]%4 or Q[1][0]%4 or Q[0][0]%4!=Q[1][1]%4:return
 mu=Q[0][0]%4; B=mod([[(Q[i][j]-mu*(i==j))//4 for j in range(2)]for i in range(2)],2)
 if B[0][1]==0 and B[1][0]==0:return
 R=[]
 for e in range(2):
  R.append(sum(mod(mm(B,[[x],[y]]),2)==[[e*x],[e*y]] for x,y in ((1,0),(0,1),(1,1))))
 if sum(R)>1:return
 return P,M,B,R
def det(M):
 return sum((1 if (i,j,k) in ((0,1,2),(1,2,0),(2,0,1)) else -1)*M[0][i]*M[1][j]*M[2][k]
            for i,j,k in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)))
def char(M):
 return [-det(M),sum(M[i][i]*M[j][j]-M[i][j]*M[j][i] for i in range(3)for j in range(i+1,3)),
         -sum(M[i][i] for i in range(3)),1]
def desired(M):
 H=char(M);a,b,c,d=H
 disc=c*c*b*b-4*d*b*b*b-4*c*c*c*a-27*d*d*a*a+18*d*c*b*a
 if disc<=0:return None
 # Check for an irrational root via a non-square irreducible quadratic or no rational root.
 import math
 n=math.lcm(*(x.denominator for x in H))
 G=[int(x*n) for x in H];r=[]
 t=max(1,abs(G[0]));q=max(1,abs(G[-1]))
 for p in range(-t,t+1):
  if p and t%p:continue
  for s in range(1,q+1):
   if q%s:continue
   x=F(p,s)
   if sum(v*x**i for i,v in enumerate(G))==0:r.append(x)
 if len(set(r))==3:return None
 return H,disc
for tr in range(200000):
 A=[[rng.randrange(-1,2) for j in range(3)] for i in range(3)]
 A8=inv(mod(A,8),8)
 if A8 is None:continue
 C=[[rng.randrange(-1,2) for j in range(3)] for i in range(3)]
 m=mod(mm(A8,mod(C,8)),8);Z=diag_cluster(m)
 if Z is None:continue
 Qq=mm(inv(A),C); J=desired(Qq)
 if J is None:continue
 P8,D,B,residue=Z
 assert mod(mm(mm(inv(P8,8),m),P8),8)==D
 # Change one rank-one coordinate block in the modular normal form to a diagonal.
 ab=not B[0][1] or not B[1][0]
 if ab:
  W=[[0,D[0][1],0],[D[1][0],0,0],[0,0,0]]
 else:W=[[4,4,0],[4,4,0],[0,0,0]]
 assert all(i==j or mod(minus(D,W),8)[i][j]==0 for i in range(3)for j in range(3))
 result=dict(trial=tr,A=A,C=C,change_of_basis_mod8=P8,pencil_normal_mod8=D,last_bits=B,
             residue_nonzero_eigenvectors=residue,rank1_correction_normal_mod8=W,
             characteristic_polynomial_Q=list(map(str,J[0])),discriminant_Q=str(J[1]))
 (P/'ternary_small_pencil_result.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,sort_keys=True));break
else: print('none')
