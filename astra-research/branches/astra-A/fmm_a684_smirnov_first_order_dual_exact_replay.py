"""Reconstruct rational dual rows and independently check each physical Laurent-repair tangent generator."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import itertools,json

def read(path):
 W=iter(open(path))
 n,m,a,b,c=map(int,next(W).split());A=[]
 for j in range(n+m):
  F=[]
  for k in range(3):
   l,*S=map(int,next(W).split());assert len(S)==2*l
   F.append(dict(zip(S[::2],S[1::2])))
  A.append(F)
 N=int(next(W));G=[]
 for j in range(N):
  q,m,*L=map(int,next(W).split());assert len(L)==3*m
  G.append((q,{(a,b):c for a,b,c in zip(L[::3],L[1::3],L[2::3])}))
 r=int(next(W));R={}
 for j in range(r):
  i,k,l,v=map(int,next(W).split());R[i,k,l]=v
 return n,(a,b,c),A,G,R
O=[]
for i in range(4):
 n,D,A,G,R=read(f'FMM-A681-Smirnov-first-order-block{i}.txt')
 for s in range(3):
  P=Path(f'FMM-A681-Smirnov-first-order-block{i}-stage{s}-dual.txt')
  F=iter(P.open());rhs,order,peeled=map(int,next(F).split())
  if not order:
   print(i,s,'unresolved by peeling',flush=True)
   O.append(dict(block=i,stage=s,closed=False));continue
  C={}
  for l in F:
   j,t,r,k,*V=map(int,l.split());assert len(V)==2*k
   C[j]=(t,r,dict(zip(V[::2],map(Fraction,V[1::2]))))
  _,r,U=C[rhs];U=U.copy();Y=Counter({r:Fraction(1)})
  for j,(_,p,K)in sorted(C.items(),key=lambda z:-z[1][0]):
   if j==rhs:continue
   v=U.get(j,0)/K[j]
   if not v:continue
   Y[p]-=v
   for k,x in K.items():U[k]=U.get(k,0)-v*x
  assert [j for j,x in U.items()if x]==[rhs]
  F0={(r//(D[1]*D[2]),(r//D[2])%D[1],r%D[2]):v for r,v in Y.items()if v}
  # No reliance on the sparse incidence file for verifying the final rational functional.
  def check(A):
   N=Counter()
   for z,v in F0.items():
    for k in range(3):
     l,m=(k+1)%3,(k+2)%3
     N[k,z[k]]+=v*A[l].get(z[l],0)*A[m].get(z[m],0)
   for (k,j),v in N.items():
    if k==2 or j!=min(A[k]):assert not v
  for x in A[:n]if s==0 else A:check(x)
  if s==2:
   for q,V in G:
    Z=Counter()
    for z,v in F0.items():Z[z[q]]+=v*V.get((z[(q+1)%3],z[(q+2)%3]),0)
    assert not any(Z.values())
  y=sum(v*R.get(z,0)for z,v in F0.items());assert y==U[rhs] and y
  X=[(*z,str(v))for z,v in sorted(F0.items())]
  print(i,s,'excluded exactly',len(F0),str(y),flush=True)
  O.append(dict(block=i,stage=s,closed=True,dual=X,rhs_value=str(y)))
with open('FMM-A684-Smirnov-first-order-dual-exact-replay.json','x')as f:json.dump(O,f,indent=2);f.write('\n')
