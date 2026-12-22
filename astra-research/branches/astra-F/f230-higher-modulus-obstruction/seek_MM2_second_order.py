#!/usr/bin/env python3
"""Exploratory search for an MM2 tape liftable mod4 but not mod8."""
from pathlib import Path
from random import Random
from itertools import product,combinations
from collections import Counter,defaultdict
import json,sys
from z3 import Solver,BitVec,BitVecVal,Extract,sat,unsat
P=Path(__file__).parent
rng=Random(620230)
def bs(x):
 while x:
  t=x&-x;yield t.bit_length()-1;x^=t
def rise(T):return sum(T[2]<<(4*(4*i+j)) for i in bs(T[0]) for j in bs(T[1]))
W=sum(rise((1<<(2*i+j),1<<(2*j+k),1<<(2*k+i))) for i,j,k in product(range(2),repeat=3))
native=tuple(sorted((1<<(2*i+j),1<<(2*j+k),1<<(2*k+i)) for i,j,k in product(range(2),repeat=3)))
strassen=((9,9,9),(12,1,10),(1,10,12),(8,5,3),(3,8,5),(5,3,8),(10,12,1))
def canon(T):return tuple(sorted(t for t,k in Counter(t for t in T if all(t)).items() if k&1))
def data(T):
 H=O=0
 for t in T:
  v=rise(t);H^=O&v;O^=v
 assert O==W
 E={}
 for t in T:
  for i in range(3):
   for j in range(4):
    v=rise(t[:i]+(1<<j,)+t[i+1:])
    while v:
     p=v.bit_length()-1
     if p not in E:E[p]=v;break
     v^=E[p]
 d=len(E)
 while H:
  p=H.bit_length()-1
  if p not in E:break
  H^=E[p]
 return d,not H
assert data(native)[1]
assert data(strassen)[1]
def flip(T):
 U=[]
 for j in range(3):
  M=defaultdict(list)
  for i,t in enumerate(T):M[t[j]].append(i)
  for v in M.values():
   for a,b in combinations(v,2):U.append((j,a,b))
 if not U:return T
 j,a,b=rng.choice(U)
 x,y=list(T[a]),list(T[b]);p,q=[i for i in range(3) if i!=j]
 if rng.getrandbits(1):p,q=q,p
 x[p]^=y[p];y[q]^=x[q]
 V=list(T);V[a]=tuple(x);V[b]=tuple(y)
 return canon(V)
def split(T):
 a=rng.randrange(len(T));b=rng.randrange(3)
 x=list(T[a]);y=x.copy();r=rng.choice([z for z in range(1,16) if z!=x[b]])
 x[b]^=r;y[b]=r
 return canon(T[:a]+(tuple(x),tuple(y))+T[a+1:])
def try_lift(T,k,ms=1200):
 S=Solver();S.set(timeout=ms)
 X=[[[BitVec('x_%s_%s_%s'%(i,j,t),k) for t in range(4)] for j in range(3)] for i in range(len(T))]
 for Tan,K in zip(T,X):
  for j in range(3):
   for i,x in enumerate(K[j]):S.add(Extract(0,0,x)==BitVecVal(Tan[j]>>i&1,1))
  for j in (0,1):
   p=(Tan[j]&-Tan[j]).bit_length()-1
   S.add(K[j][p]==1)
 for xyz in product(range(4),repeat=3):
  i,j,z=xyz;L=[g[0][i]*g[1][j]*g[2][z] for t,g in zip(T,X) if (t[0]>>i|t[1]>>j|t[2]>>z)&1 or k>3]
  S.add(sum(L,BitVecVal(0,k))==BitVecVal(W>>(16*i+4*j+z)&1,k))
 return S.check()
# Low Jacobian rank is useful for biasing the tests; it is not itself an obstruction.
origin=canon(strassen);minr=64;pool=[];seen=set();status=Counter()
Q=[origin,native]
for trial in range(400):
 T=Q[trial%2]
 for q in range(100):
  if len(T)<9 and rng.random()<.30:T=split(T)
  else:T=flip(T)
  if len(T)<7:raise AssertionError
  if T in seen:continue
  seen.add(T);r,ok=data(T)
  if not ok:status['first_obstacle']+=1;continue
  if r>=64:status['regular']+=1;continue
  if len(T)>9:continue
  pool.append((r,len(T),T))
print('scout',len(seen),dict(status),'liftable_singular_candidates',len(pool),flush=True)
rng.shuffle(pool)
pool.sort(key=lambda q:q[0]) 
for j,(r,n,T) in enumerate(pool[:int(sys.argv[1]) if len(sys.argv)>1 else 120]):
 x=try_lift(T,3);print('test',j,'Jr',r,'n',n,str(x),flush=True)
 if x==unsat:
  assert try_lift(T,2,20000)==sat
  f=dict(n=n,jacobian=r,terms=T,target_coeff=W)
  print('candidate',f,flush=True)
  (P/'MM2_first_lift_yes_second_no.json').write_text(json.dumps(f,indent=2)+'\n')
  break
