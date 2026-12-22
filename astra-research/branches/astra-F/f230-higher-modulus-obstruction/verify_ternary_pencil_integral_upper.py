#!/usr/bin/env python3
"""Construct four-term tapes through sample higher moduli using only unit pivots."""
from pathlib import Path
from itertools import product
import json
P=Path(__file__).parent
D=json.loads((P/'ternary_small_pencil_result.json').read_text())
A=D['A'];B=D['C'];S0=D['change_of_basis_mod8']
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mm(X,Y):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*Y)]for a in X]
def sub(X,Y):return [[a-b for a,b in zip(u,v)]for u,v in zip(X,Y)]
def mt(u,v):return [[a*b for b in v]for a in u]
def mod(M,p):return [[x%p for x in r]for r in M]
def inv(M,p):
 n=len(M);L=[list(x)+u for x,u in zip(M,eye(n))]
 for i in range(n):
  j=next(k for k in range(i,n) if L[k][i]&1)
  L[i],L[j]=L[j],L[i];w=pow(L[i][i],-1,p);L[i]=[x*w%p for x in L[i]]
  for j in range(n):
   if j!=i:L[j]=[(x-L[j][i]*y)%p for x,y in zip(L[j],L[i])]
 return [r[n:] for r in L]
def conjugate(M,P,p):return mod(mm(mm(inv(P,p),M),P),p)
def improve(M,P,groups,lo,k):
 # projected blocks have distinct diagonal residues; off-block entries initially
 # vanish mod 2^lo and are killed by unit shears.
 p=1<<k;n=len(M)
 for b in range(lo,k):
  T=eye(n)
  for i,j in product(range(n),repeat=2):
   if groups[i]!=groups[j]:T[i][j]=(M[i][j]>>b&1)<<b
  M=conjugate(M,T,p);P=mod(mm(P,T),p)
 assert all(i==j or groups[i]==groups[j] or M[i][j]==0 for i,j in product(range(n),repeat=2))
 return M,P
def verify(k):
 p=1<<k
 H=mod(mm(inv(A,p),B),p);M=conjugate(H,S0,p)
 M,S=improve(M,S0,(0,0,1),3,k)
 N=[[(M[i][j]-3*(i==j))//4 for j in range(2)]for i in range(2)]
 if k==3:u=v=[1,1];Q=eye(2)
 else:
  for a,b,c in product(range(2),repeat=3):
   u=[1,1+2*a];v=[1+2*b,1+2*c];W=sub(N,mt(u,v))
   P0=[[(W[i][j]-(i==j))//2 for j in range(2)]for i in range(2)]
   if (P0[0][0]+P0[1][1])%2==1 and (P0[0][0]*P0[1][1]-P0[0][1]*P0[1][0])%2==0:break
  else:raise AssertionError
  eig=[]
  for t in (0,1):
   E=next([x,y] for x,y in ((1,0),(0,1),(1,1)) if mod(mm(P0,[[x],[y]]),2)==[[t*x],[t*y]])
   eig.append(E)
  Q=[list(r) for r in zip(*eig)]
  L=conjugate(P0,Q,1<<(k-3));_,Q=improve(L,Q,(0,1),1,k-3)
 Q=[[*Q[0],0],[*Q[1],0],[0,0,1]]
 u0=[4*u[0],4*u[1],0];v0=[*v,0]
 T=mod(mm(S,Q),p)
 D=conjugate(sub(M,mt(u0,v0)),Q,p)
 assert all(i==j or D[i][j]==0 for i,j in product(range(3),repeat=2))
 X=mm(A,T);Y=inv(T,p)
 W=mm(mm(A,S),[[x]for x in u0]);V=mm([v0],inv(S,p))[0]
 F=[[0]*3 for _ in range(3)]
 for i,j in product(range(3),repeat=2):
  F[i][j]=sum(X[i][k]*Y[k][j]*D[k][k] for k in range(3))+W[i][0]*V[j]
 assert mod(F,p)==mod(B,p) and mod(mm(X,Y),p)==mod(A,p)
 return dict(modulus=p,diagonal=[D[i][i] for i in range(3)],rank_one_correction_u=u,rank_one_correction_v=v)
R=[verify(k) for k in range(3,17)]
(P/'verify_ternary_pencil_integral_upper_result.json').write_text(json.dumps(R,indent=2)+'\n')
print(json.dumps(R[:3]+[R[-1]],sort_keys=True))
