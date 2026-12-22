#!/usr/bin/env python3
from itertools import product
from random import Random
from pathlib import Path
import json
def mm(A,B,p):
 return [[sum(a*b for a,b in zip(r,c))%p for c in zip(*B)] for r in A]
def tr(A):return sum(r[i] for i,r in enumerate(A))
def zero(A):return not any(any(r) for r in A)
def I(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def conjugating_pair(n,p,R):
 # Accumulate explicit inverses via transvections, no numerical determinant.
 A,B=I(n),I(n)
 if n==1:return A,B
 for _ in range(3*n):
  i,j=R.sample(range(n),2);z=R.randrange(p)
  for k in range(n):A[i][k]=(A[i][k]+z*A[j][k])%p;B[k][j]=(B[k][j]-z*B[k][i])%p
 assert mm(A,B,p)==I(n)
 return A,B
def matrix(m,n,p,q):
 v=[]
 for _ in range(m*n):v.append(q%p);q//=p
 return [v[i*n:(i+1)*n] for i in range(m)]
R=Random(96791357)
out={}
for p in (2,3,5,7):
 n=2;U=[matrix(n,n,p,k) for k in range(p**(n*n))]
 # Exhaustive at p=2,3; p>=5 use random packed rectangular exact cycles below.
 small=0
 if p in (2,3):
  z=[[zero(mm(A,B,p)) for B in U] for A in U]
  for a,b,c in product(range(len(U)),repeat=3):
   if z[a][b] and z[b][c] and z[c][a]:
    assert tr(mm(mm(U[a],U[b],p*p),U[c],p*p))% (p*p)==0
    small+=1
 count=0
 for h in range(200):
  ra,rb,rc=[R.randrange(1,4) for _ in range(3)]
  m,n,k=[x+R.randrange(0,4) for x in (ra+rc,rb+ra,rc+rb)]
  A=[[0 for j in range(n)] for i in range(m)]
  B=[[0 for j in range(k)] for i in range(n)];C=[[0 for j in range(m)] for i in range(k)]
  for i in range(ra):A[i][rb+i]=1
  for i in range(rb):B[i][rc+i]=1
  for i in range(rc):C[i][ra+i]=1
  assert zero(mm(A,B,p)) and zero(mm(B,C,p)) and zero(mm(C,A,p))
  U,Ui=conjugating_pair(m,p,R);V,Vi=conjugating_pair(n,p,R);W,Wi=conjugating_pair(k,p,R)
  A=mm(mm(U,A,p),Vi,p);B=mm(mm(V,B,p),Wi,p);C=mm(mm(W,C,p),Ui,p)
  assert zero(mm(A,B,p)) and zero(mm(B,C,p)) and zero(mm(C,A,p))
  for q in range(3):
   X,Y,Z=[[[a+p*R.randrange(p) for a in v] for v in m0] for m0 in (A,B,C)]
   assert tr(mm(mm(X,Y,p*p),Z,p*p))%(p*p)==0
   count+=1
 out[p]={'complete_square_2_cycles':small,'arbitrary_rectangular_lifts':count}
P=Path(__file__).resolve().parent
(P/'trace_zero_complex_replay_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
