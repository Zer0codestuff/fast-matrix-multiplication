#!/usr/bin/env python3
"""Exact 336-term Brent tangent from three-subspace decomposition; no 64G matrix."""
import json,hashlib
from pathlib import Path
from itertools import product,combinations
import numpy as np
from flint import fmpz_mat
from verify_D873_DPS48_full_tangent import raw,gauge,mod

def Z(A):return fmpz_mat(A.tolist())
def standard():
 A=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64)
 B=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64)
 C=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64)[:,[0,2,1,3]]
 S=np.stack((A,B,C),axis=1)
 J=np.zeros((7,12,4,4,4),np.int64)
 for h,(a,b,c) in enumerate(S):
  for i in range(4):J[h,i,i,:,:]=np.outer(b,c);J[h,4+i,:,i,:]=np.outer(a,c);J[h,8+i,:,:,i]=np.outer(a,b)
 return S,J.reshape(84,64)
def choose(A,p=1009):
 G,r=mod(A.T%p,p).rref()
 P=[next(j for j in range(len(A))if G[i,j])for i in range(r)]
 return A[P]
def invnt(S,J,K,expected):
 nterms,_,d=S.shape
 p=1009
 assert all(mod((S[:,a,:,None]*S[:,b,None,:]).reshape(nterms,-1)%p,p).rank()==nterms for a,b in combinations(range(3),2))
 assert not np.any(K@J.astype(np.int64))
 # K is exact and independent mod p; exact full-kernel dimension from a suitable J minor.
 assert mod(K%p,p).rank()==len(K)==expected
 assert mod(J%p,p).rank()==len(J)-len(K)
 ZK=Z(K)
 C=[np.arange(len(J)).reshape(nterms,3,d)[:,a,:].ravel().tolist()for a in range(3)]
 projections=[]
 for a in range(3):
  Ka=fmpz_mat([[ZK[i,j]for i in range(len(K))]for j in C[a]])
  H,r=Ka.nullspace()
  if not r: raise ValueError('unexpected zero two-axis kernels')
  projections.append((r,fmpz_mat([[H[i,j]for i in range(len(K))]for j in range(r)])*ZK))
 pair=(projections[2][0],projections[1][0],projections[0][0])
 a=C[0]
 B=fmpz_mat([[M[i,j]for j in a]for r,M in (projections[2],projections[1])for i in range(r)])
 g=pair[0]+pair[1]-B.rank()
 N=len(J)-expected
 s=3*nterms*d-sum(pair)+g-N
 B={7:g,3:pair[0]-g,5:pair[1]-g,6:pair[2]-g}
 for i in (0,1,2):B[1<<i]=nterms*d-sum(B[j]for j in (3,5,6,7)if j&(1<<i))-s
 B[0]=J.shape[1]-N
 assert all(x>=0 for x in B.values())and sum(B.values())+2*s==J.shape[1]
 out=dict(atom_counts=B,triangles=s,dimensions=(nterms*d,)*3,pair_intersection_dims=pair,
          triple_intersection_dim=g,sum_rank=N,variables=len(J),kernel=expected)
 print(out,flush=True)
 return B,s,out
def main():
 P=Path('verify-D873-DPS48-full-tangent.json')
 S,d,J=raw();K=[]
 for row in json.loads(P.read_text())['tangent_basis']:
  a=np.zeros(2304,np.int64)
  for i,v in row:a[i]=v
  K.append(a)
 K=choose(np.r_[gauge(S),K])
 B,s,outer=invnt(S,J,K,151)
 S0,J0=standard()
 # same physical gauge builder, substituting 2x2.
 G=[]
 X=S0.reshape(7,3,2,2)
 for i,a in product(range(7),range(2)):
   Y=np.zeros_like(X);Y[i,a]=X[i,a];Y[i,2]=-X[i,2];G.append(Y.reshape(-1))
 for a,x,y in product(range(3),range(2),range(2)):
   E=np.eye(4,dtype=np.int64)[2*x+y].reshape(2,2)
   Y=np.zeros_like(X);Y[:,a]=E@X[:,a];Y[:,(a-1)%3]=-X[:,(a-1)%3]@E;G.append(Y.reshape(-1))
 C,t,inner=invnt(S0,J0,choose(np.stack(G)),23)
 q0=sum(x*y for a,x in B.items()for b,y in C.items()if a&b)
 q1=sum(x*min(a.bit_count(),2)for a,x in B.items())*t
 q2=sum(y*min(b.bit_count(),2)for b,y in C.items())*s
 q3=3*s*t
 q=q0+q1+q2+q3;variables=336*192
 O=dict(exact=True,source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),outer=outer,inner=inner,
        four_contributions=[q0,q1,q2,q3],jacobian_rank=q,variables=variables,full_tangent=variables-q)
 f=Path('verify-D1067-DPS48-Strassen-Kronecker-exact-full-tangent.json');j=json.dumps(O,indent=2)+'\n';f.write_text(j)
 print('large tangent',O,'SHA',hashlib.sha256(j.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
