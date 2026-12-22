#!/usr/bin/env python3
"""Replay all 36 coefficients and a real submersion Jacobian, over exact Q."""
from fractions import Fraction as Q
import json

def solve(cols,y):
 M=[[Q(x) for x in r] for r in zip(*cols)]
 M=[r+[Q(x)] for r,x in zip(M,y)]
 row=0;piv=[]
 for j in range(len(cols)):
  i=next((i for i in range(row,len(M)) if M[i][j]),None)
  if i is None:continue
  M[i],M[row]=M[row],M[i]
  d=M[row][j];M[row]=[x/d for x in M[row]]
  for k in range(len(M)):
   if k==row or not M[k][j]:continue
   c=M[k][j];M[k]=[x-c*z for x,z in zip(M[k],M[row])]
  piv.append(j);row+=1
  if row==len(M):break
 assert all(not r[-1] for r in M[row:])
 z=[Q(0)]*len(cols)
 for i,j in enumerate(piv):z[j]=M[i][-1]
 return z,piv

def outer(x,y):return [r*c for r in x for c in y]
def E(n,j):return [int(k==j) for k in range(n)]
def M(i,j):return outer(E(3,i),E(3,j))
def diff(u,v):return [x-y for x,y in zip(u,v)]
BC=[]
for i,j,s in ((0,1,1),(1,2,1),(0,2,2)):
 b=[int(k==i)+s*int(k==j) for k in range(3)]
 c=[int(k==i)-s*int(k==j) for k in range(3)]
 BC.extend(((b,c),(c,b)))
S=[[int(i==j) for i in range(3) for j in range(3)]]+[diff(M(i,j),M(j,i)) for i,j in ((0,1),(0,2),(1,2))]
D=[outer(b,c) for b,c in BC]
A=list(zip(*(solve(D,s)[0] for s in S)))
for k in range(4):
 for l in range(9):assert sum(A[i][k]*D[i][l] for i in range(6))==S[k][l]
def prod(a,b,c):return [p*q*r for p in a for q in b for r in c]
J=[]
for a,(b,c) in zip(A,BC):
 J +=[prod(E(4,i),b,c) for i in range(4)]
 J +=[prod(a,E(3,i),c) for i in range(3)]
 J +=[prod(a,b,E(3,i)) for i in range(3)]
_,piv=solve(J,[0]*36)
assert len(piv)==36
# Determinant of selected rational minor.
mat=[[Q(x) for x in r] for r in zip(*(J[i] for i in piv))];det=Q(1)
for j in range(36):
 k=next(k for k in range(j,36) if mat[k][j])
 if k!=j:mat[j],mat[k]=mat[k],mat[j];det=-det
 d=mat[j][j];det*=d
 for k in range(j+1,36):
  c=mat[k][j]/d;mat[k]=[x-c*z for x,z in zip(mat[k],mat[j])]
answer={'formula':[{'A':[str(x) for x in a],'B':b,'C':c} for a,(b,c) in zip(A,BC)],'Brent_checks':36,'Jacobian_shape':[36,60],'pivots':piv,'det':str(det)}
print(json.dumps(answer,indent=2))
