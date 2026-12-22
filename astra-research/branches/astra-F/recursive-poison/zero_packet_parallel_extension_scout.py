#!/usr/bin/env python3
"""Try repeated Fano-dual parallel extensions for further shortening."""
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
import json
from itertools import product
from zero_packet_cp7_full_bank import bits,xor,span,ip,rep
P=Path(__file__).parent
def sub(m):
 u=m
 while True:
  yield u
  if not u:return
  u=(u-1)&m
def legal(n,B,C):
 Y,Z=span(B),span(C); d,e=len(B),len(C); full=(1<<n)-1
 def h(V):
  P=[0];H=[0]
  for w in V:H += [a^(b&w) for a,b in zip(H,P)];P+=[b^w for b in P]
  return H
 Hb,Hc=h(B),h(C)
 KB=[x for x in range(1<<n) if all(not ip(x,u) for u in B)]
 KC=[x for x in range(1<<n) if all(not ip(x,u) for u in C)]
 for j,y in enumerate(Y):
  if not j:continue
  U=[s for s in KC if not s&~y]
  for k,z in enumerate(Z):
   if not k or y&z:continue
   R=[s for s in KB if not s&~z]
   Q=(Hb[j]&z)^(Hc[k]&y)
   yz=sum(k<<(e*l) for l in bits(j))
   free=full^(y|z)
   for a,b,w in product(R,U,sub(free)):
    x=a^b^w
    if not x:continue
    yield sum(yz<<(d*e*l) for l in bits(x)),ip(x,Q),(x,j,k)
def solve(n,B,C,cap):
 A=list(legal(n,B,C))
 m=len(A); r=n*len(B)*len(C)
 F=lil_matrix((r+2,m+r+1));cnt=np.zeros(r+1)
 for j,(v,h,_) in enumerate(A):
  for i in bits(v|(h<<r)):F[i,j]=1;cnt[i]+=1
  F[r+1,j]=1
 for i in range(r+1):F[i,m+i]=-2
 lo=np.zeros(r+2);lo[r]=1;hi=lo.copy();hi[-1]=cap
 opt=milp(c=np.concatenate((np.ones(m),np.zeros(r+1))),integrality=np.ones(m+r+1),
          bounds=Bounds(0,np.concatenate((np.ones(m),np.floor(cnt/2)))),
          constraints=LinearConstraint(F.tocsr(),lo,hi),options={'time_limit':12})
 Y=[] if opt.x is None else [j for j in range(m) if opt.x[j]>.5]
 if Y:
  assert xor(A[j][0] for j in Y)==0 and xor(A[j][1] for j in Y)==1 and len(Y)<=cap
 return m,opt.status,[A[j][2] for j in Y]
best=27;found=[]
for n in (9,10):
 E=(1<<n)-256
 B0=[30,42,76,135|E]
 variants=[B0, [30,42,76|E,135], [30|E,42|E,76|E,135]]
 R0=[0,E,E+1,E+2,E+6,E+31,E+127,256|128,256|1|8,256|2|4]
 seen=set()
 for B in variants:
  for t in R0:
   R=rep(x for x in (127,t) if x)
   if any(x.bit_count()==1 for x in span(R)):continue
   k=(tuple(B),tuple(sorted(span(R))))
   if k in seen:continue
   seen.add(k)
   C=rep(x for x in range(1<<n) if all(not ip(x,w) for w in R))
   g,st,T=solve(n,B,C,best-1)
   print(n,B,R,'atoms',g,'status',st,'length',len(T) if T else None,flush=True)
   if T:
    best=len(T)
    found.append(dict(n=n,B=B,C=C,length=best,terms=T))
    (P/'zero_packet_parallel_extension_short_witness.json').write_text(json.dumps(found,indent=2)+'\n')
