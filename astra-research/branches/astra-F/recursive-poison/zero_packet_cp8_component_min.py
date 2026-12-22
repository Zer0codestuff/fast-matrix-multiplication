#!/usr/bin/env python3
"""Exploratory short-witness solver with stable paired-matroid partitioning."""
from pathlib import Path
from collections import defaultdict
import json,itertools,sys
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
from zero_packet_cp7_full_bank import bits,xor,rep,ip,solve
from zero_packet_cp8_affine_code_explore import leg
from zero_packet_cp8_intrinsic_legal import legal
P=Path(__file__).parent
def components(pairs,d):
 K=sorted(set(pairs));ids={p:j for j,p in enumerate(K)}
 D=list(range(len(K)))
 def root(j):
  while D[j]!=j:D[j]=D[D[j]];j=D[j]
  return j
 B={};ind=[]
 for j,(x,y) in enumerate(K):
  v=sum(y<<(d*i) for i in bits(x));h=0
  while v:
   p=v&-v
   if p not in B:
    B[p]=(v,h^(1<<len(ind)));ind.append(j);break
   a,b=B[p];v^=a;h^=b
  else:
   for b in bits(h):D[root(ind[b])]=root(j)
 return {p:root(i) for i,p in enumerate(K)}
def prune(L,S):
 P=[]
 for i,j in ((0,1),(0,2),(1,2)):
  d=components([(t[i],t[j]) for _,_,t in L],S[j])
  if len(d)<13:return
  P.append(d)
 buckets=defaultdict(list)
 for v,h,t in L:
  key=tuple(g[t[i],t[j]] for g,(i,j) in zip(P,((0,1),(0,2),(1,2))))
  buckets[key].append((v,h,t))
 if len(buckets)==1:
  if solve(L) is not None:yield L
 else:
  for T in buckets.values():
   if len(T)>=13:yield from prune(T,S)
def minimize(A,S,cap):
 n=len(A);r=np.prod(S,dtype=int);g=int(r)+1
 P=defaultdict(list)
 for j,(v,h,t) in enumerate(A):
  for q,(i,k) in enumerate(((0,1),(0,2),(1,2))):P[q,t[i],t[k]].append(j)
 T=list(L for L in P.values() if len(L)>1)
 M=lil_matrix((g+1+len(T),n+g));cnt=np.zeros(g)
 for j,(v,h,_) in enumerate(A):
  for i in bits(v|(h<<(g-1))): M[i,j]=1;cnt[i]+=1
  M[g,j]=1
 for i in range(g):M[i,n+i]=-2
 for i,L in enumerate(T,g+1):
  for j in L:M[i,j]=1
 low=np.zeros(g+1+len(T));low[g-1]=1;high=low.copy();high[g]=cap;high[g+1:]=1
 st=milp(c=np.concatenate((np.ones(n),np.zeros(g))),integrality=np.ones(n+g),
         bounds=Bounds(0,np.concatenate((np.ones(n),np.floor(cnt/2)))),
         constraints=LinearConstraint(M.tocsr(),low,high),options={'time_limit':4})
 I=[] if st.x is None else [j for j in range(n) if st.x[j]>.5]
 if I:
  assert xor(A[j][0] for j in I)==0 and xor(A[j][1] for j in I)==1
  assert len(I)<=cap
 return st.status,[A[j][2] for j in I]
rows=[]
if len(sys.argv)>1 and sys.argv[1]=='full':
 for s in (P/'zero_packet_exact_rank8_full_bank_result.log').read_text().splitlines():
  if not s.startswith('chart '):continue
  d,e,n,*M=map(int,s.split()[1:]);assert len(M)==d+e
  V=[[1<<j for j in range(8)],M[:d],M[d:]];rows.append((n,V))
else:
 for s in (P/'zero_packet_rank8_two_hyperplanes_result.log').read_text().splitlines():
  if not s.startswith('chart '):continue
  d,p,q,n,*B=map(int,s.split()[1:]);assert len(B)==d
  if p>q:continue # include the interchanged presentation of equal outer margins.
  V=[rep(x for x in range(256) if not ip(x,p)),B,rep(x for x in range(256) if not ip(x,q))]
  rows.append((n,V))
best=27
for j,(n,V) in enumerate(sorted(rows)):
 A=list(leg(*V[1:]) if len(V[0])==8 else legal(V))
 assert n==len(A)
 S=list(map(len,V))
 K=list(prune(A,S))
 assert K # a compatible odd dependency exists, and all such require ≥13.
 st=[]
 for X in K:
  z,T=minimize(X,S,best-1);st.append(z)
  if T:
   best=len(T)
   out=dict(V=V,S=S,length=len(T),terms=T,mode=sys.argv[1],chart=j)
   print('short',json.dumps(out),flush=True)
   (P/'zero_packet_cp8_component_shorter.json').write_text(json.dumps(out,indent=2)+'\n')
 print(j,n,'group_atoms',[len(x) for x in K],'status',st,'best',best,flush=True)
