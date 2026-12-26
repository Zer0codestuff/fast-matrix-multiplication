#!/usr/bin/env python3
"""Independent exact finite algebra controls, not probability proof or numeric timing."""
from fractions import Fraction as F
from itertools import permutations, product
from collections import Counter
import json, random
R=random.Random(271226)
cnt=Counter()
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(A): return [list(z) for z in zip(*A)]
def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in tr(B)] for row in A]
def mv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(A,t): return [[x*t for x in a] for a in A]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def va(x,y): return [a+b for a,b in zip(x,y)]
def vs(x,t): return [a*t for a in x]
def col(A,i): return [a[i] for a in A]
def rm(m,n): return [[F(R.randint(-7,7),R.randint(1,5)) for j in range(n)] for i in range(m)]
def eq(A,B,key):
    assert A==B, key
    cnt[key]+=sum(map(len,A)) if A and isinstance(A[0],list) else len(A)
def giv(n,a,b,c,s):
    W=eye(n); W[a][a]=c; W[b][b]=c; W[a][b]=-s; W[b][a]=s
    return W
# Literal adaptive canonical reorientation, where the rotation and coefficients
# depend on already seen entries. Include repeated/dependent query.
for n in range(2,8):
  for m in range(1,7):
   for case in range(6):
    A=rm(m,n); Q=eye(n); saved=[]; X=[]; vals=[]
    for j in range(n):
      sig=1 if not saved or saved[-1][0]>=0 else -1
      W=giv(n,j,j+1,F(3,5),sig*F(4,5)) if j+1<n else eye(n)
      Q=mm(Q,W); eq(mm(tr(Q),Q),eye(n),'orthogonal_updates')
      V=mm(A,tr(Q))
      for x,y in zip(X,vals): eq(mv(V,x),y,'old_query_preserved')
      new=col(Q,j); eq(mv(V,new),col(A,j),'new_canonical_column')
      x=vs(new,F(j+1,3)); y=vs(col(A,j),F(j+1,3))
      for i in range(j):
        a=F((i+1)*sig,j+2)
        x=va(x,vs(col(Q,i),a)); y=va(y,vs(col(A,i),a))
      eq(mv(V,x),y,'literal_adaptive_answer')
      X.append(x); vals.append(y); saved.append(col(A,j))
      if j:
        d=va(X[0],vs(x,-2)); dy=va(vals[0],vs(y,-2))
        eq(mv(V,d),dy,'dependent_query')
# Entire transcript distribution equality for finite signed-permutation
# right-invariant law, adaptive choices among coordinate directions.
def signed_perms(n):
  for p in permutations(range(n)):
    for s in product((-1,1),repeat=n):
      Q=[[F(0) for _ in range(n)] for _ in range(n)]
      for j,i in enumerate(p): Q[i][j]=F(s[j])
      yield Q
def trans(A,sim):
    n=len(A[0]); remaining=list(range(n)); out=[]
    for j in range(n-1):
      k=(sum(out[-1]) + 3*j if out else F(1))
      i=remaining.pop(int(abs(k))%len(remaining))
      d=-1 if k<0 else 1
      answer=col(A,j) if sim else vs(col(A,i),d)
      out.append(tuple(answer))
    return tuple(out)
for n in range(2,6):
  # fixed unequal labeled columns
  H=[[F((i+1)*(j+2)+j*j) for j in range(n)] for i in range(3)]
  t0=Counter(); t1=Counter()
  for Q in signed_perms(n):
    A=mm(H,Q); t0[trans(A,False)]+=1; t1[trans(A,True)]+=1
  assert t0==t1
  cnt['finite_adaptive_transcripts']+=sum(t0.values())
# Cross-Gram with actual matrix/vector products and cycles.
for m in range(1,7):
 for n in range(1,7):
  for q in range(1,5):
   A=rm(m,n); X=rm(n,q); Y=rm(n,q)
   eq(mm(tr(mm(A,X)),mm(A,Y)),mm(mm(tr(X),mm(tr(A),A)),Y),'cross_gram')
# Exact expectation of one distinct-sample cycle for independent finite
# symmetric samples of a known covariance (not Gaussian variance estimate).
for r in range(1,4):
 for k in range(1,5):
  S=[[F((i+1)*(j+2)%5-2,j+1) for j in range(r)] for i in range(r)]
  C=mm(S,tr(S)); P=eye(r)
  for _ in range(k): P=mm(P,C)
  target=sum(P[i][i] for i in range(r))
  sample=[mv(S,list(s)) for s in product((-1,1),repeat=r)]
  total=F(0)
  for row in product(sample,repeat=k):
   val=F(1)
   for i in range(k): val*=dot(row[i],row[(i+1)%k])
   total+=val; cnt['literal_cycle_products']+=1
  assert total==target*len(sample)**k
  cnt['moment_expectations']+=1
# Exact invariant involution and skew support via actual matrix blocks.
for n in range(1,7):
 for case in range(15):
  B=rm(n,n); I=eye(n); Z=sc(I,0)
  A=[I[i]+B[i] for i in range(n)]+[Z[i]+sc(I,-1)[i] for i in range(n)]
  S=[I[i]+sc(B,F(-1,2))[i] for i in range(n)]+[Z[i]+I[i] for i in range(n)]
  Si=[I[i]+sc(B,F(1,2))[i] for i in range(n)]+[Z[i]+I[i] for i in range(n)]
  D=[I[i]+Z[i] for i in range(n)]+[Z[i]+sc(I,-1)[i] for i in range(n)]
  eq(mm(A,A),eye(2*n),'involution')
  eq(mm(S,Si),eye(2*n),'eigenbasis_inverse')
  eq(mm(mm(S,D),Si),A,'known_spectrum')
  K=sc(add(A,sc(tr(A),-1)),F(1,2))
  Q=sc(mm(K,K),-1)
  B1=sc(mm(B,tr(B)),F(1,4)); B2=sc(mm(tr(B),B),F(1,4))
  eq(Q,[B1[i]+Z[i] for i in range(n)]+[Z[i]+B2[i] for i in range(n)],'imaginary_support_square')
  z=F(case+2,3) if case!=1 else F(2)
  if z*z==1: continue
  eq(mm(add(sc(eye(2*n),z),sc(A,-1)),sc(add(sc(eye(2*n),z),A),1/(z*z-1))),eye(2*n),'resolvent')
for i in range(1,401):
 s=F(i,37); H=[[F(1),s],[s,1+s*s]]
 assert H[0][0]*H[1][1]-H[0][1]*H[1][0]==1
 assert H[0][0]+H[1][1]==2+s*s
 # Algebraic roots of lambda^2-(2+s²)lambda+1 where lambda=(sqrt(4+s²)+s)^2/4:
 a=1+s*s/2; b=s/2; d=4+s*s
 assert a*a+b*b*d-(2+s*s)*a+1==0
 assert 2*a*b-(2+s*s)*b==0
 cnt['two_by_two_gram_roots']+=1
# Conditional invisible symmetric projector average: fixed visible coordinates,
# average over all signed permutations of remaining coordinates.
for n in range(2,7):
 for q in range(n):
  v=[F(i+1,11) for i in range(n)]
  P=[[F(0) for _ in range(n)] for _ in range(n)]
  count=0
  for Q in signed_perms(n-q):
   w=v[:q]+mv(Q,v[q:]); count+=1
   for i in range(n):
    for j in range(n): P[i][j]+=w[i]*w[j]
  P=sc(P,F(1,count)); z=sum(x*x for x in v[q:])/(n-q)
  E=[[v[i]*v[j] if i<q and j<q else z if i==j and i>=q else F(0) for j in range(n)] for i in range(n)]
  eq(P,E,'invisible_projector')
print(json.dumps(dict(sorted(cnt.items())),sort_keys=True,indent=2))
