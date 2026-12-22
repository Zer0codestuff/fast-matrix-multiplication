#!/usr/bin/env python3
"""Subset dimension lower bounds for the common-output Strassen×pencil tape."""
from pathlib import Path
import numpy as np,json
from itertools import product,combinations
from verify_D873_DPS48_full_tangent import mod
def main():
 P=1009
 A=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64)
 B=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64)
 C=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64)
 T=[[]for i in range(3)];R=[];keys=[]
 def norm(v):
   i=next((x for x in v if x),None)
   return tuple(int(q)*pow(int(i),-1,P)%P for q in v)if i else ()
 for mask in range(128):
   I=[i for i in range(7)if mask>>i&1]
   if I:
     ranks=[mod(M[I]%P,P).rank()for M in (A,B,C)]
     Q,r=mod(C[I]%P,P).rref();K=np.array(Q.tolist(),np.int64)[:r]
   else:ranks=[0,0,0];K=np.zeros((0,4),np.int64)
   keys.append(K)
   R.append((len(I),*ranks))
 def sp(a,b):
   U=keys[a];V=keys[b]
   if not len(U):return V
   if not len(V):return U
   W=np.concatenate((U,V))
   Q,r=mod(W,P).rref()
   return np.array(Q.tolist(),np.int64)[:r]
 # Once order of product blocks is ignored, the C relation is symmetric by sign.
 B0={};G=set();bad={};mm={}
 for a,b in combinations(range(128),2):
   for j in (a,b):pass
 # dim(U intersection V intersection W) over ordinary C 4-space.
 # dim(U∩V∩W) = 4-rank sum of annihilators.
 N=[]
 for u in keys:
   if not len(u):J=np.eye(4,dtype=np.int64)
   else:
     X,s=mod(u,P).nullspace();J=np.array(X.tolist(),np.int64).T[:s]
   N.append(J)
 for a in range(128):
  for b in range(a,128):
   V=np.concatenate((N[a],N[b]));E=mod(V,P).rref();V=np.array(E[0].tolist(),np.int64).reshape(-1,4)[:E[1]]
   for c in range(b,128):
    k=sum(R[d][0]for d in (a,b,c))
    if k==0 or k>12:continue
    V0=np.concatenate((V,N[c]));z=4-mod(V0,P).rank()
    ranks=[sum(R[d][i]for d in (a,b,c))for i in (1,2,3)];ranks[2]-=z
    e=sum(ranks)-2*k
    if e<mm.get(k,1000):mm[k]=e
    if k>=2 and e<=1:bad.setdefault(k,[]).append([a,b,c,ranks,z])
 print('dimension slack',mm,'bad representatives',[(k,len(v))for k,v in bad.items()],flush=True)
 doc=dict(prime=P,dimension_slack=mm,potential_failures={k:v for k,v in bad.items()},semisimple_C_plane_intersection=True)
 f=Path('scout-D1051-DPS48-triple-packet-Strassen-subset-barrier.json');f.write_text(json.dumps(doc,indent=2)+'\n')
if __name__=='__main__':main()
