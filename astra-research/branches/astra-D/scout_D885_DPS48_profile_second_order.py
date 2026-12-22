#!/usr/bin/env python3
"""Rank-profile subvariety inside gauge-sliced exact DPS48 Brent germ."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations
from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import numpy as np
from flint import nmod_mat,fmpq_mat
import json,hashlib
from verify_D873_DPS48_full_tangent import raw

def main():
 P=Path('verify-D873-DPS48-full-tangent.json')
 J=Path('verify-D875-DPS48-full-exact-second-order.json')
 p=1009;T,ds,_=raw();A=T.reshape(48,3,4,4)
 H=np.zeros((10,48,3,4,4),np.int64);HH=H.reshape(10,2304)
 for i,L in enumerate(json.loads(P.read_bytes())['tangent_basis']):
  for j,v in L:HH[i,j]=v
 jet=json.loads(J.read_bytes());T2=np.zeros((55,2304),np.int64)
 for i,L in enumerate(jet['second_order_coeffs']):
  for j,v in L:T2[i,j]=v
 d=jet['second_order_common_denominator']
 def nmod(E):return nmod_mat(*E.shape,(E%p).reshape(-1).tolist(),p)
 E=[];idx=[];cof=[]
 for i in range(48):
  for a in range(3):
   B=A[i,a]
   m=(i>=32)+2
   for s in combinations(range(4),m):
    for t in combinations(range(4),m):
     F=B[np.ix_(s,t)]
     if m==2:P0=np.array([[F[1,1],-F[1,0]],[-F[0,1],F[0,0]]],np.int64)
     else:
      P0=np.empty((m,m),np.int64)
      for j in range(m):
       for l in range(m):
        D=np.delete(np.delete(F,j,0),l,1)
        P0[j,l]=(-1)**(j+l)*(D[0,0]*D[1,1]-D[0,1]*D[1,0])
     E.append(np.einsum('ij,kij->k',P0,H[:,i,a][:,s][:,:,t]))
     idx.append((i,a,s,t));cof.append(P0)
 E=np.array(E,np.int64);assert nmod(E).rank()==3
 re,rr=fmpq_mat(*E.shape,E.reshape(-1).tolist()).rref();assert rr==3
 piv=[next(j for j in range(10)if re[i,j])for i in range(3)]
 free=[j for j in range(10)if j not in piv]
 K=np.zeros((10,7),dtype=object)
 for j,h in enumerate(free):
  K[h,j]=Q(1)
  for i,q in enumerate(piv):K[q,j]=-Q(str(re[i,h]))
 for i in range(7):
  h=lcm(*(Q(v).denominator for v in K[:,i]))
  for k in range(10):K[k,i]=int(h*K[k,i])
 K=np.array(K,np.int64);assert not np.any(E@K)
 m2=list(combinations_with_replacement(range(7),2));map0={m:k for k,m in enumerate(m2)}
 m10=[tuple(m) for m in jet['exact_second_order_monomials']]
 W=np.zeros((28,55),np.int64)
 for u,v in m2:
  w=map0[u,v]
  for k,(i,j) in enumerate(m10):
   W[w,k]=K[i,u]*K[j,v]+(K[i,v]*K[j,u]if u!=v else 0)
 B1=(K.T@HH).reshape(7,48,3,4,4)
 B2=(W@T2).reshape(28,48,3,4,4)
 assert max(int(np.max(np.abs(K))),int(np.max(np.abs(W))))<10**7
 # Coefficient sizes here are modest and exact int64 multiplication bounded.
 assert int(np.max(np.abs(T2)))*int(np.max(np.abs(W)))*55<2**60
 assert int(np.max(np.abs(B1)))**2*int(np.max(np.abs(A)))*d*10+int(np.max(np.abs(B2)))*int(np.max(np.abs(A)))**2*20<2**61
 F=[]
 for P0,(i,a,s,t) in zip(cof,idx):
  G=np.einsum('ij,kij->k',P0,B2[:,i,a][:,s][:,:,t])
  m=len(s);A0=A[i,a][np.ix_(s,t)]
  H0=B1[:,i,a][:,s][:,:,t]
  for pp in permutations(range(m)):
   sign=(-1)**sum(pp[k]>pp[l]for k in range(m)for l in range(k+1,m))
   for j,l in combinations(range(m),2):
    k0=next((k for k in range(m)if k not in (j,l)),None)
    ga=(int(A0[k0,pp[k0]])if k0 is not None else 1)*sign*d
    if not ga:continue
    for v,(u,w) in enumerate(m2):
     G[v]+=ga*(int(H0[u,j,pp[j]])*int(H0[w,l,pp[l]])+(int(H0[w,j,pp[j]])*int(H0[u,l,pp[l]])if u!=w else 0))
  F.append(G)
 F=np.array(F,np.int64)
 Qn=np.column_stack([E[:,piv],F])
 qq=nmod(Qn).rank()-3
 rf,exactrank=fmpq_mat(*Qn.shape,Qn.reshape(-1).tolist()).rref()
 print('extra quadratic obstruction rank mod',p,qq,'exact',exactrank-3,'piv',piv)
 Led=[next(j for j in range(31)if rf[i,j])for i in range(exactrank)]
 assert Led[:3]==[0,1,2]
 doc=dict(tangent_cert_sha=hashlib.sha256(P.read_bytes()).hexdigest(),second_order_sha=hashlib.sha256(J.read_bytes()).hexdigest(),
   jacobian_minor_count=len(E),profile_essential_dim=7,profile_normal_rank=3,kernel=K.tolist(),
   extra_quadratic_normal_rank=exactrank-3,quadratic_monomials=m2,
   quadratic_obstructions=[[str(rf[i,j])for j in range(3,31)]for i in range(3,exactrank)])
 st=json.dumps(doc,indent=2)+'\n';Path('scout-D885-DPS48-profile-second-order.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
