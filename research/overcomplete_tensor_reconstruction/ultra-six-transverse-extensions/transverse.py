#!/usr/bin/env python3
"""Exact reconstruction of transverse commuting extensions of tensor slices."""
import itertools, json, math
from fractions import Fraction
Q=Fraction
C=itertools.combinations
def I(n):return [[Q(i==j)for j in range(n)]for i in range(n)]
def tr(A):return [list(r)for r in zip(*A)]
def add(A,B):return [[a+b for a,b in zip(r,s)]for r,s in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(r,s)]for r,s in zip(A,B)]
def neg(A):return [[-x for x in r]for r in A]
def mm(A,B):
 assert len(A[0])==len(B)
 return [[sum(a*b for a,b in zip(r,s))for s in zip(*B)]for r in A]
def comm(A,B):return sub(mm(A,B),mm(B,A))
def nz(A):return any(any(r)for r in A)
def hcat(A,B):return [r+s for r,s in zip(A,B)]
def pivot(A):
 T=[list(map(Q,v))for v in A];n=len(T[0]);j=0;inds=[]
 for i in range(n):
  t=next((k for k in range(j,len(T))if T[k][i]),None)
  if t is None:continue
  T[t],T[j]=T[j],T[t];q=T[j][i];T[j]=[x/q for x in T[j]]
  for k in range(len(T)):
   if k==j:continue
   p=T[k][i]
   if p:T[k]=[x-p*y for x,y in zip(T[k],T[j])]
  inds.append(i);j+=1
 return T[:j],inds
def rank(A):return len(pivot(A)[1])
def kernel(A,n=None):
 if not A:return I(n)
 T,J=pivot(A);n=len(A[0])
 return [[int(j==t) if j not in J else -T[J.index(j)][t]for j in range(n)]for t in range(n)if t not in J]
def rows(A):return pivot(A)[0]
def inter(A,B,d):return kernel(kernel(A,d)+kernel(B,d),d)
def inv(A):
 n=len(A);B,k=pivot(hcat(A,I(n)))
 if k[:n]!=list(range(n)):return None
 return [r[n:]for r in B]
def left(A):
 # A is tall and injective; choose independent rows for a left inverse.
 k=len(A[0]);J=pivot(tr(A))[1]
 assert len(J)==k
 L=inv([A[j]for j in J]);assert L
 return [[r[J.index(j)]if j in J else 0 for j in range(len(A))]for r in L]
def analysis(A,k,detail=False,pencils=False,spaces=None):
 # A are the nonidentity slices after right-normalizing an invertible slice.
 A=[[list(map(Q,r))for r in M]for M in A];m=len(A);d=len(A[0])
 assert m>=3 and d>=2*k and all(len(M)==d and all(len(r)==d for r in M)for M in A)
 pairs=list(C(range(m),2));Z={};ranks=[]
 for i,j in pairs:
  G=comm(A[i],A[j]);Z[i,j]=G;Z[j,i]=neg(G)
  r=rank(G);ranks.append(r)
 if max(ranks)>2*k:return {"status":"commutator obstruction","ranks":ranks}
 if min(ranks)!=2*k:return {"status":"not transverse: pair rank","ranks":ranks}
 row=[];col=[];pencil_ranks=[]
 if spaces is not None:
  row,col=spaces
 else:
  for i in range(m):
   E=I(d);F=I(d)
   for j in range(m):
    if i!=j:
     E=inter(E,rows(Z[i,j]),d);F=inter(F,rows(tr(Z[i,j])),d)
   if pencils:
    j,l=[t for t in range(m)if t!=i][:2]
    for v in range(1,k+1):
     G=add(Z[i,j],[[v*x for x in r]for r in Z[i,l]])
     z=rank(G);pencil_ranks.append(z)
     if z>2*k:return {"status":"pencil rank obstruction","ranks":ranks,"pencil_ranks":pencil_ranks}
     if z<2*k:return {"status":"not transverse: pencil rank","ranks":ranks,"pencil_ranks":pencil_ranks}
     E=inter(E,rows(G),d);F=inter(F,rows(tr(G)),d)
   row.append(E);col.append(tr(F))
 dims=[[len(q)for q in row],[len(q[0])if q else 0 for q in col]]
 if min(itertools.chain(*dims))<k:return {"status":"intersection obstruction","ranks":ranks,"dims":dims}
 if max(itertools.chain(*dims))!=k:return {"status":"not transverse: intersection dimension","ranks":ranks,"dims":dims}
 K={}
 for i,j in pairs:
  c=hcat(col[i],col[j]);r=row[i]+row[j]
  if rank(c)!=2*k or rank(r)!=2*k:return {"status":"not transverse: block basis","ranks":ranks,"dims":dims,"pair":[i,j]}
  coef=mm(mm(left(c),Z[i,j]),tr(left(tr(r))))
  assert mm(mm(c,coef),r)==Z[i,j]
  blocks=[[ [w[y*k:(y+1)*k] for w in coef[x*k:(x+1)*k]]for y in range(2)]for x in range(2)]
  if nz(blocks[0][0]) or nz(blocks[1][1]):
   return {"status":"diagonal block obstruction","ranks":ranks,"dims":dims,"pair":[i,j],"coef":coef}
  K[i,j]=neg(blocks[0][1]);K[j,i]=blocks[1][0]
  assert inv(K[i,j]) and inv(K[j,i])
 X={0:I(k)};Y={}
 while len(X)+len(Y)<2*m:
  old=len(X)+len(Y)
  for (i,j),B in sorted(K.items()):
   if i in X and j not in Y:Y[j]=mm(inv(X[i]),B)
   if j in Y and i not in X:X[i]=mm(B,inv(Y[j]))
  assert old<len(X)+len(Y)
 for (i,j),B in sorted(K.items()):
  T=mm(X[i],Y[j])
  if T!=B:return {"status":"cycle obstruction","ranks":ranks,"dims":dims,"pair":[i,j],"observed":B,"predicted":T}
 L=[mm(col[i],X[i])for i in range(m)];R=[mm(Y[i],row[i])for i in range(m)];D={}
 for i,j in pairs:
  V=hcat(L[i],neg(L[j]));rhs=sub(mm(A[j],L[i]),mm(A[i],L[j]));s=mm(left(V),rhs)
  if mm(V,s)!=rhs:return {"status":"top-right obstruction","ranks":ranks,"dims":dims,"pair":[i,j],"residual":sub(mm(V,s),rhs)}
  for a,t in ((i,s[k:]),(j,s[:k])):
   if a in D and D[a]!=t:return {"status":"bottom block mismatch","ranks":ranks,"dims":dims,"pair":[i,j],"slice":a,"first":D[a],"second":t}
   D[a]=t
 E=[hcat(A[i],L[i])+hcat(R[i],D[i])for i in range(m)]
 for i,j in pairs:
  W=comm(E[i],E[j])
  if nz(W):return {"status":"other block obstruction","ranks":ranks,"dims":dims,"pair":[i,j],"residual":W}
 return {"status":"unique commuting extension","ranks":ranks,"pencil_ranks":pencil_ranks,"dims":dims,**({"extension":E} if detail else{})}
if __name__=="__main__":
 import sys
 d=json.load(sys.stdin);print(json.dumps(analysis(d["normalized_slices"],d["codimension"],True,d.get("pencils",False)),default=str,indent=2))
