"""Upper-space constraints for symmetrized one-duplicate deletion equations.
All matrices encode exact integer maps.  Modular rank only lowers codimension.
"""
from functools import lru_cache
from itertools import product,permutations
from math import comb
from pathlib import Path
import numpy as np
from flint import nmod_mat
from collections import defaultdict
import sys,json,time
p=65521;n=12;tt=time.monotonic()
def code(E):return sum(int(q)<<(4*i)for i,q in enumerate(E))
def decode(x):return tuple((x>>(4*i))&15 for i in range(12))
def sw(E):return tuple(y for i,j in zip(E[::2],E[1::2])for y in (j,i))
def can(E,anti=False):
 A=tuple(y for v in sorted(zip(E[::2],E[1::2]))for y in v)
 Q=sw(E)
 B=tuple(y for v in sorted(zip(Q[::2],Q[1::2]))for y in v)
 u,v=code(A),code(B)
 if anti:return min(u,v),1 if u<v else -1 if v<u else 0
 return min(u,v)
@lru_cache(None)
def low_subs(E,k):
 if not E:return (((),1),)
 H=[]
 for a in range(min(k,E[0])+1):
  H.extend(((a,*V),comb(E[0],a)*v)for V,v in low_subs(E[1:],k-a))
 return tuple(H)
def go(fn,m,include_two):
 T=json.loads(Path(fn).read_bytes());d=T['degree'];cols=[decode(e)for e in T['orbit_codes']];n=len(cols);A={}; C0={}; make_probe=False
 def add(key,j,v):
  if not v:return
  B0=C0 if make_probe else A
  V=B0.get(key)
  if V is None:V=B0.setdefault(key,np.zeros(n,dtype=np.int64))
  V[j]+=v
 for j,E in enumerate(cols):
  # derivative in the deleted overall color-imbalance direction
  for i,t in enumerate(E):
   if t:
    F=list(E);F[i]-=1;k,s=can(F,True);add(('translation',k),j,s*(-1)**i*t)
  # value and first outside derivative on every one-exception subspace.
  for F in (E,sw(E)):
   P=list(zip(F[::2],F[1::2]))
   for i,(a,b) in enumerate(P):
    add(('local',a,b),j,1)
    for k,(u,v) in enumerate(P):
     if k!=i:
      add(('local_d',a,b),j,u)
      add(('local_cross_same',a,b),j,u*v)
      for z,(u1,v1) in enumerate(P):
       if z!=i and z!=k:add(('local_cross_distinct',a,b),j,u*v1)
   if include_two:
    for i,(a,b) in enumerate(P):
     for k,(u,v) in enumerate(P):
      if k==i:continue
      for a0,b0,u0,v0 in product(range(min(4,a)+1),range(min(4,b)+1),range(min(4,u)+1),range(min(4,v)+1)):
       x,y=a0+b0,u0+v0
       if not x or not y:continue
       if d==11:
        if (x>=4 or y>=4)or(x>=3 and y>=2)or(y>=3 and x>=2):continue
       elif d==12:
        if (x>=4 and y>=2)or(y>=4 and x>=2):continue
       else:raise ValueError(d)
       add(('two',a0,b0,u0,v0),j,comb(a,a0)*comb(b,b0)*comb(u,u0)*comb(v,v0))
  # All extra probes used for finite exact jet identities.
  make_probe=True
  for F,w in low_subs(E,min(d,m+3)):
   if sum(F)>m:add(('meanProbe',can(F)),j,w)
  for F in (E,sw(E)):
   P=list(zip(F[::2],F[1::2]))
   for i,(a,b) in enumerate(P):
    for k,(u,v) in enumerate(P):
     if i==k:continue
     for a0,b0,u0,v0 in product(range(min(5,a)+1),range(min(5,b)+1),range(min(5,u)+1),range(min(5,v)+1)):
      x,y=a0+b0,u0+v0
      if x and y:add(('twoProbe',a0,b0,u0,v0),j,comb(a,a0)*comb(b,b0)*comb(u,u0)*comb(v,v0))
  make_probe=False
  # rank-one Schur pairing at the pure mean: wedge of any two columns
  # vanishes there; each 2-minor vanishes to order at least two.
  for F,w in low_subs(E,m):
   add(('mean',can(F)),j,w)
 for key in ('translation','local','local_d','local_cross_same','local_cross_distinct','mean','two'):
  R=[v.tolist()for k,v in A.items()if k[0]==key]
  C=nmod_mat(R,p)if R else None
  print(key,len(R),C.rank()if R else 0,flush=True)
 V=np.asarray(list(A.values()),dtype=np.int64)%p
 C=nmod_mat(V.tolist(),p);r=C.rank()
 M=np.asarray(T['coefficient_rows'],dtype=np.int64)
 bad=int(np.count_nonzero((M.astype(np.float64)@V.T.astype(np.float64)).astype(np.int64)%p));print('upper',n-r,'constraints',r,'modrow',T['rank'],'bad',bad,'secs',time.monotonic()-tt,flush=True)
 W=np.asarray(list(C0.values()),dtype=np.int64)%p; keys=list(C0)
 B0=nmod_mat(V.tolist(),p);RR,k=B0.rref();RR=np.asarray(RR.tolist()[:k],dtype=np.int64)
 piv=[int(np.flatnonzero(row)[0])for row in RR]
 assert len(piv)*(p-1)**2<2**53
 W=(W-(W[:,piv].astype(np.float64)@RR.astype(np.float64)).astype(np.int64))%p
 ids=[];seen=set()
 for i,row in enumerate(W):
  j=np.flatnonzero(row)
  if not len(j):continue
  z=tuple(map(int,row*pow(int(row[j[0]]),-1,p)%p))
  if z not in seen:ids.append(i);seen.add(z)
 X=W[ids];print('new probe rows',len(X),flush=True)
 Y,r0=nmod_mat((((M.astype(np.float64)@X.T.astype(np.float64)).astype(np.int64))%p).tolist(),p).nullspace()
 import math
 Z=[]
 for j in range(r0):
  a=np.asarray([Y[i,j]for i in range(len(X))],dtype=np.int64)
  z=a@X%p
  if not np.any(z):continue
  Z.append([z.tolist(),[[keys[ids[i]],int(w) if w<=p//2 else int(w)-p]for i,w in enumerate(a)if w]])
 rank=nmod_mat([z for z,_ in Z],p).rank() if Z else 0
 print('new constraints from probe span',len(Z),rank,flush=True)
 Path(fn.replace('.json','-EXTRA-PROBES.json')).write_text(json.dumps(dict(gap=n-r-T['rank'],extra_constr_rank=rank,combos=[Q for _,Q in Z]),indent=2)+'\n')
if __name__=='__main__':go(sys.argv[1],int(sys.argv[2]),bool(int(sys.argv[3])))
