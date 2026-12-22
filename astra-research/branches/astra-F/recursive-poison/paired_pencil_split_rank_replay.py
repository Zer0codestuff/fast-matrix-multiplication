#!/usr/bin/env python3
"""Falsification replay for the simultaneous block lifting lemma of F201."""
from pathlib import Path
from itertools import product
import json
def base(m,n,at):return tuple(tuple(at(i,j) for j in range(n)) for i in range(m))
def block(kind,k,value=0):
 if kind=='F':return k,k,base(k,k,lambda i,j:int(i==j)),base(k,k,lambda i,j:int(i==j)*value+int(j==i+1))
 if kind=='I':return k,k,base(k,k,lambda i,j:int(j==i+1)),base(k,k,lambda i,j:int(i==j))
 m,n=(k,k+1) if kind=='R' else (k+1,k)
 return m,n,base(m,n,lambda i,j:int(i==j)),base(m,n,lambda i,j:int(j==i+1) if kind=='R' else int(i==j+1))
def split(A,p):
 if not A or not A[0]:return 0
 q=p*p;A=[list(v) for v in A];m,n=len(A),len(A[0]);r=0
 while r<m and r<n:
  z=next(((i,j) for i in range(r,m) for j in range(r,n) if A[i][j]%p),None)
  if z is None:break
  i,j=z;A[r],A[i]=A[i],A[r]
  for row in A:row[r],row[j]=row[j],row[r]
  u=pow(A[r][r],-1,q)
  for i in range(r+1,m):
   if A[i][r]%q:
    s=A[i][r]*u%q
    for j in range(r,n):A[i][j]=(A[i][j]-s*A[r][j])%q
  r+=1
 if any(A[i][j]%q for i in range(r,m) for j in range(r,n)):return None
 return r
def KK(P,Q):
 m,n,U,V=P;a,b,X,Y=Q
 return tuple(tuple(U[i][j]*X[u][v]+V[i][j]*Y[u][v] for j,v in product(range(n),range(b))) for i,u in product(range(m),range(a)))
R={}
for p in (2,3,5,7):
 q=p*p
 small=[block('I',k) for k in range(1,5)]+[block(x,k) for k,x in product(range(5),('L','R'))]
 pval={u:(0 if u==0 else (-pow((-pow(u,-1,p))%p,-1,q))%q) for u in range(p)}
 assert all(pval[u]%p==u for u in pval)
 A=small+[block('F',k,pval[t]) for t,k in product(range(p),range(1,5))]
 B=small+[block('F',k,t) for t,k in product(range(p),range(1,5))]
 ph=0
 for P in A:
  m,n,U,V=P
  for x in range(p):
   lift_x=(-pval[(-x)%p])%q
   assert lift_x%p==x
   assert split(base(m,n,lambda i,j:lift_x*U[i][j]+V[i][j]),p) is not None
   ph+=1
  assert split(U,p) is not None
  ph+=1
 pair=0
 for P,Q in product(A,B):
  assert split(KK(P,Q),p) is not None,(p,P,Q)
  pair+=1
 R[p]={'projective_specializations':ph,'paired_canonical_blocks':pair}
P=Path(__file__).resolve().parent
(P/'paired_pencil_split_rank_replay_result.json').write_text(json.dumps(R,indent=2)+'\n')
print(R)
