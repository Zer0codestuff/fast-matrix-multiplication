#!/usr/bin/env python3
"""Finite support + sign solver for a graded F3 width-four corner11 tape."""
from itertools import product,combinations
from random import Random
import sys,json
rng=Random(10103)
path=sys.argv[1]if len(sys.argv)>1 else "C-FMM-1002-width4-corner-F3-adaptive-best.json"
W0=json.load(open(path)); assert W0["h"]==0
R,T,s2,s3,s4=W0["weights"]
r=[0,R];s=[0,s2,s3,s4];t=[0,T]
wa={10*i+k:r[i-1]+s[k-1]for i in(1,2)for k in range(1,5)if(i,k)!=(1,1)}
wb={10*k+j:-s[k-1]+t[j-1]for k in range(1,5)for j in(1,2)}
wc={10*i+j:-r[i-1]-t[j-1]for i in(1,2)for j in(1,2)}
ids=[sorted(x)for x in(wa,wb,wc)]
X=W0["state"];n=len(X)
coord={};I=0; base=0; bv=0
for j,T0 in enumerate(X):
 for k,F in enumerate(T0):
  for i,val in enumerate(F):
   coord[j,k,i]=1<<I;I+=1
   if val:base|=coord[j,k,i]
   if val==2:bv|=coord[j,k,i]
qs=[]
for a,b,c in product(*ids):
 if wa[a]+wb[b]+wc[c]>0:continue
 signs=[coord[n0,0,ids[0].index(a)]|coord[n0,1,ids[1].index(b)]|coord[n0,2,ids[2].index(c)]for n0 in range(n)]
 target=int(a%10==b//10 and a//10==c//10 and b%10==c%10)
 qs.append((signs,target))
const=1<<I
def reduce(a,B):
 while a&~const:
    j=a&(-a)
    q=B.get(j)
    if q is None:break
    a^=q
 return a
def put(a,B):
 a=reduce(a,B)
 if a==const:return False
 if a:B[a&(-a)]=a
 return True
# Echelon reduce normally; map residual form down to unconstrained coords.
def free(a,B):
 out=0
 while a&~const:
    j=a&(-a)
    q=B.get(j)
    if q is None:out|=j;a^=j
    else:a^=q
 return a|out
def first_mask(support):
 B={};C=[]
 for si,t in qs:
    A=tuple(x for x in si if x&support==x)
    m=len(A);z=(t-m)%3
    if not m:
        if z:return None
    elif m==1:
        if z==2 or not put(A[0]^(const if z else 0),B):return None
    elif m==2:
        if z==1:
            if not put(A[0]^A[1]^const,B):return None
        else:
            c=const if z==2 else 0
            if not put(A[0]^c,B)or not put(A[1]^c,B):return None
    elif m==3 and z==0:
        if not put(A[0]^A[1],B)or not put(A[1]^A[2],B):return None
    else:C.append((A,z))
 return B,C
nodes=0
def search(B,C,cap):
 global nodes
 nodes+=1
 if nodes>cap:return None
 top=None
 keep=[]
 for cluster,z in C:
    A=tuple(free(x,B)for x in cluster)
    # enumerate feasible operation signs, reducing only the small liaison of parities
    m=len(A); feas=[]
    for q in range(1<<m):
        if q.bit_count()%3!=z:continue
        L={}
        if all(put(a^(const if q>>j&1 else 0),L)for j,a in enumerate(A)):
            feas.append((q,L))
    if not feas:return None
    if len(feas)==1:
        q,L=feas[0]
        if all(not (a&~const)for a in A):continue
        for a in L.values():
            if not put(a,B):return None
        continue
    keep.append((cluster,z))
    # Cheap implied affine hull in the m signs.
    dif=[q^feas[0][0]for q,L in feas[1:]]
    implied=False
    for d in range(1,1<<m):
        if any((d&z0).bit_count()%2 for z0 in dif):continue
        a=const if (d&feas[0][0]).bit_count()%2 else 0
        for j,x in enumerate(A):
            if d>>j&1:a^=x
        if a and reduce(a,B):
            if not put(a,B):return None
            implied=True
    score=(len(feas),-min(len(L)for q,L in feas))
    if implied:
        continue
    if top is None or score<top[0]:
        top=score,feas
 if top is None:
    if keep:return search(B,keep,cap)
    # Complete arbitrary free coefficients, near the initial signs.
    Z=bv
    for i,b in sorted(B.items(),reverse=True):
        if ((b&Z).bit_count()%2)!=bool(b&const):Z^=i
    return Z
 for q,L in top[1]:
    C0=B.copy()
    if all(put(a,C0)for a in L.values()):
        res=search(C0,keep,cap)
        if res is not None:return res
 return None
def masks():
 yield base
 for j in range(I):yield base^(1<<j)
 for i in range(I):
  for j in range(i):yield base^(1<<j)^(1<<i)
 for trial in range(20000):
  U=rng.sample(range(I),3+trial%4)
  yield base^sum(1<<j for j in U)
for q,S in enumerate(masks()):
 C=first_mask(S)
 if C is None:
    if not q:print("BASIC SUPPORT linear contradiction",flush=True)
    continue
 nodes=0
 V=search(*C,3000)
 if q<5 or q%4000==0:print("scope",q,S.bit_count(),len(C[0]),len(C[1]),nodes,flush=True)
 if V is not None:
    Q=[[[0]*len(F)for F in T0]for T0 in X]
    for (j,k,i),bit in coord.items():
        if S&bit:Q[j][k][i]=2 if V&bit else 1
    for a,b in qs:assert sum((2 if b0&V and (b0&V).bit_count()%2 else 1)for b0 in a if b0&S==b0)%3==b
    W0.update(state=Q,fit=[0,0])
    with open("C-FMM-1010-width4-corner-F3-sign-witness.json","w")as f:json.dump(W0,f)
    print("FOUND support sign witness",q,flush=True)
    break
else:print("NO HIT IN SCOPE",q,flush=True)
