#!/usr/bin/env python3
"""Exact elementary two-leg 2-adic specialization, using mod-4 cancellation."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
from itertools import product
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from strassen_nested_robust_cyclic_algebra_utility import stable_subsets,val,mask,act,subspaces,mul,span

def mod(a,k):return [Q(x).numerator*pow(Q(x).denominator,-1,k)%k for x in a]

def Bmat(U):
 J=[];S={0}
 for x in sorted(U)+list(range(1,16)):
  if x not in S:J.append(x);S|={u^x for u in S}
 assert len(J)==4 and span(J[:len(U).bit_length()-1])==U
 R=[[int(J[j]>>i&1) for j in range(4)] for i in range(4)];B=[[int(i==j) for j in range(4)] for i in range(4)]
 for i in range(4):
  k=next(k for k in range(i,4) if R[k][i]&1)
  R[k],R[i]=R[i],R[k];B[k],B[i]=B[i],B[k]
  for j in range(4):
   if j!=i and R[j][i]&1:
    R[j]=[a+b for a,b in zip(R[j],R[i],strict=True)];B[j]=[a+b for a,b in zip(B[j],B[i],strict=True)]
 assert all(R[i][j]%2==(i==j) for i in range(4) for j in range(4))
 T=[v*(2 if i<len(U).bit_length()-1 else 1) for i,b in enumerate(B) for v in b]
 return T

def inv(A):
 R=[[Q(A[4*i+j]) for j in range(4)]+[Q(int(i==j)) for j in range(4)] for i in range(4)]
 for j in range(4):
  k=next(k for k in range(j,4) if R[k][j]);R[k],R[j]=R[j],R[k];a=R[j][j];R[j]=[x/a for x in R[j]]
  for i in range(4):
   if i!=j:
    a=R[i][j];R[i]=[x-a*y for x,y in zip(R[i],R[j],strict=True)]
 return [x for a in R for x in a[4:]]

R=[]
for name,rows in catalog():
 if len(sys.argv)>1 and name not in sys.argv[1:]:continue
 wt=[];A=[];B=[];C=[];C4=[]
 for a,b,c in rows:
  M=[min(val(x) for x in v) for v in (a,b,c)];wt.append(sum(M));U,V,W=([Q(x)*Q(2)**(-e) for x in T] for T,e in zip((a,b,c),M,strict=True))
  A.append(mask(U));B.append(mask(V));C.append(mask(W));C4.append(mod(W,4))
 if sum(v<0 for v in wt)!=16:continue
 img=lambda M:span(act(M,1<<j) for j in range(4));Im=[img(a) for a in A];ImC=[img(c) for c in C];Ker=[frozenset(u for u in range(16) if act(b,u)==0) for b in B];KC=[frozenset(u for u in range(16) if act(c,u)==0) for c in C]
 HA=[{u:sum(((sum(M[4*i+j] for j in range(4) if u>>j&1)//2)%2)<<i for i in range(4)) for u in K} for M,K in zip(C4,KC,strict=True)]
 layers=[]
 for U,V in product(subspaces,repeat=2):
  L=[]
  for j,w in enumerate(wt):
   a=int(Im[j]<=U);b=-int(not(V<=Ker[j]));c=0
   if any(act(C[j],u) not in V for u in U):c=-1
   elif ImC[j]<=V and U<=KC[j] and all(HA[j][u] in V for u in U):c=1
   L.append(w+a+b+c)
  layers.append((sum(x<0 for x in L),sorted(U),sorted(V),L))
 r=min(layers);P0,R0=Bmat(frozenset(r[1])),Bmat(frozenset(r[2]));IP,IR=inv(P0),inv(R0)
 exact=[sum(min(val(x) for x in T) for T in (mul(P0,a,4),mul(b,IR,4),mul(mul(R0,c,4),IP,4))) for a,b,c in rows]
 assert exact==r[3]
 print(name,'2 shifted legs optimum',r[0],'flags',r[1],r[2],'valuation counts',{x:r[3].count(x) for x in sorted(set(r[3]))},flush=True)
 R.append((name,r,P0,R0))
(P/'strassen_nested_two_elementary_lattice_gap_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
