#!/usr/bin/env python3
"""13+13 all-characteristic primary seeds: exact Laurent cross flips, bounded BFS."""
from F761_integral_corner_scout import X13
import F763_integral_corner_LAURENT_JET_SCOUT as S
from F769_width8_cross_companion_LAURENT_flip_scout import inv2,pos
from itertools import product,combinations
from random import Random
from collections import defaultdict
import sys,json,time

def core(M,p):
 return S.mod(M,p)
def put(F,i,e,x,p):
 x=(F.get((i,e),0)+x)%p
 if x:F[i,e]=x
 else:F.pop((i,e),None)
def transform(X,Pa,Pc,step,amp,p):
 Qa=inv2(Pa,p);Qc=inv2(Pc,p)
 Y=[]
 for A,B,C in X:
  a={};b={};c={}
  for (i,e),v in A.items():
   r,k=divmod(i,10)
   for j in (1,2):put(a,10*(r+4)+j,e*step,int(v)*Qa[pos(j,k)]*pow(amp,e,p),p)
  for (i,e),v in B.items():
   j,k=divmod(i,10)
   for r,s in product((1,2),repeat=2):put(b,10*r+s,e*step,int(v)*Pa[pos(j,r)]*Pc[pos(s,k)]*pow(amp,e,p),p)
  for (i,e),v in C.items():
   r,k=divmod(i,10)
   for j in (1,2):put(c,10*(r+4)+j,e*step,int(v)*Qc[pos(k,j)]*pow(amp,e,p),p)
  Y.append((a,b,c))
 return Y

def canon(Y,p):
 Z=[]
 for t in Y:
  vv=tuple(map(S.val,t));v=sum(vv)
  if v>0:continue
  # Rotate total Laurent value into the first mode and projectively normalize.
  ef=v,0,0
  ff=[];s=1
  for k,F in enumerate(t):
   head=min((i,x)for (i,e),x in F.items() if e==vv[k])[1]
   if k==0:scale=1
   else:scale=pow(head,-1,p);s=s*head%p
   ff.append({(i,e-vv[k]+ef[k]):x*scale%p for (i,e),x in F.items()if e-vv[k]<=-v})
  Z.append(({ix:a*s%p for ix,a in ff[0].items()},ff[1],ff[2]))
 return Z
def statekey(Z):
 return tuple(sorted(tuple(tuple(sorted(f.items()))for f in t)for t in Z))

def normal(F,p):
 v=S.val(F);h=min((i,x)for (i,e),x in F.items()if e==v)[1];z=pow(h,-1,p)
 return v,h,{(i,e-v):x*z%p for (i,e),x in F.items()}
def steps(X,p,rng):
 n=len(X)
 # Shared leading factors grouped exactly, allows mixed support after first cross flip.
 for q in range(3):
  C=[normal(t[q],p) for t in X]
  B=defaultdict(list)
  for i,(v,h,F) in enumerate(C):
   B[tuple(sorted((j,x)for (j,e),x in F.items()if e==0))].append(i)
  a,b=[j for j in range(3) if j!=q]
  for grp in B.values():
   for i,j in combinations(grp,2):
    if i<13 and j<13 and all(max(k for k,e in f)<50 for f in (X[i][a],X[j][a])):continue
    for i,j in [(i,j),(j,i)]:
     fi,fj=C[i][2],C[j][2]
     diff=min((k[1] for k in set(fi)|set(fj) if fi.get(k,0)!=fj.get(k,0)),default=999)
     vs=tuple(map(S.val,X[j]));vt=tuple(map(S.val,X[i]))
     # absorb scalar/Laurent normalization of shared leg into first affected A.
     for de in range(-4,3):
      net=vs[a]+C[j][0]+vt[b]+de
      if net>0 or net+diff<=0:continue
      # choose induced movement of A_i and C_j in standardized q gauge
      for lam in (1,p-1):
       A=[list(t)for t in X];A[i][a]=A[i][a].copy();A[j][b]=A[j][b].copy()
       S.add(A[i][a],X[j][a],lam*C[j][1]*pow(C[i][1],-1,p)%p,p,de+C[j][0]-C[i][0])
       S.add(A[j][b],X[i][b],-lam,p,de)
       Y=canon(A,p)
       yield Y,(q,i,j,de,lam,diff)

def fixed(p,scan,steps2):
 X0=[tuple(core(F,p)for F in t)for t in X13]
 eye=(1,0,0,1)
 ref=S.brent(canon(X0+transform(X13,eye,eye,1,1,p),p),p)
 tgt={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,9)for k,j in product((1,2),repeat=2)}
 assert ref==tgt
 gl=[z for z in product((-1,0,1),repeat=4) if (z[0]*z[3]-z[1]*z[2])%p and next(x for x in z if x)!=-1]
 rng=Random(796)
 charts=[(a,b,s,c)for a,b,s,c in product(gl,gl,(1,2,3),(1,-1))]
 rng.shuffle(charts)
 charts[:0]=[(eye,eye,s,c)for s,c in product((1,2,3),(1,-1))]
 seen=set();count=0;ok=0;time0=time.monotonic()
 for ch in charts[:scan]:
  Z=canon(X0+transform(X13,*ch,p),p)
  assert S.brent(Z,p)==tgt
  if len(Z)<26:return dict(ch=ch,len=len(Z),p=p,result=repr(Z),count=count)
  cand=list(steps(Z,p,rng))
  rng.shuffle(cand)
  for Y,mv in cand[:120]:
   ys=statekey(Y)
   if ys in seen:continue
   seen.add(ys);count+=1
   if S.brent(Y,p)!=tgt:raise AssertionError((ch,mv,Y))
   if len(Y)<26:return dict(ch=ch,len=len(Y),p=p,result=repr(Y),mv=mv,count=count)
   for W,mv2 in S.eliminations(Y,p,0):
    assert S.brent(W,p)==tgt
    if len(W)<26:return dict(ch=ch,len=len(W),p=p,result=repr(W),mv=[mv,mv2],count=count)
   if ok<steps2:
    ok+=1
    cand2=list(steps(Y,p,rng));rng.shuffle(cand2)
    for K,mv3 in cand2[:15]:
      if statekey(K)in seen:continue
      seen.add(statekey(K));count+=1
      assert S.brent(K,p)==tgt
      if len(K)<26:return dict(ch=ch,len=len(K),p=p,result=repr(K),mv=[mv,mv3],count=count)
      for W,mv2 in S.eliminations(K,p,0):
       assert S.brent(W,p)==tgt
       if len(W)<26:return dict(ch=ch,len=len(W),p=p,result=repr(W),mv=[mv,mv3,mv2],count=count)
 return dict(p=p,count=count,steps2=ok,charts=scan,seconds=time.monotonic()-time0,result=None)
if __name__=='__main__':print(json.dumps(fixed(*map(int,sys.argv[1:]))),flush=True)
