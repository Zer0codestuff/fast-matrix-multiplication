#!/usr/bin/env python3
"""Exact slice determinant of the odd-prime border-16 exceptional residual."""
from pathlib import Path
import numpy as np,json
from flint import fmpq as Q,fmpq_mat,fmpz_mpoly_ctx,nmod_mat
from itertools import product
from collections import Counter

def det(M,R):
 A=[list(v)for v in M];n=len(A);prev=R.constant(1);sig=1
 for j in range(n-1):
  p=next((k for k in range(j,n)if A[k][j]),None)
  if p is None:return R.constant(0)
  if p!=j:A[p],A[j]=A[j],A[p];sig=-sig
  e=A[j][j]
  for k in range(j+1,n):
   for l in range(j+1,n):
    z=A[k][l]*e-A[k][j]*A[j][l]
    A[k][l]=z//prev
   A[k][j]=R.constant(0)
  prev=e
 return A[n-1][n-1]*sig
def main():
 E=json.loads(Path('verify-D994-DPS48-integral-residual-char0-border16.json').read_bytes())
 A=np.zeros(4096,np.int64)
 for i,v in E['integral_constant_residual_nonzeros']:A[i]=v
 A=A.reshape(16,16,16)
 C=[]
 for a in range(3):
  B=fmpq_mat(256,16,A.swapaxes(0,a).reshape(16,-1).T.copy().reshape(-1).tolist())
  K,n=B.rref();assert n==8
  C.append([next(j for j in range(16)if K[i,j])for i in range(8)])
 Q0=A[np.ix_(*C)]
 P=[]
 for a in range(3):
  R=fmpz_mpoly_ctx.get(tuple('abcdefgh'),'deglex');X=R.gens()
  W=Q0.swapaxes(0,a)
  H=[[sum((int(W[i,j,k])*X[i]for i in range(8)if W[i,j,k]),R.constant(0))for k in range(8)]for j in range(8)]
  f=det(H,R)
  print('axis',a,'det support',len(f),flush=True)
  c,V=f.factor()
  print('factor',c,[(int(p.total_degree()),int(e),str(p)[:150])for p,e in V],flush=True)
  P.append(dict(axis=a,exact_det_scalar=str(c),factors=[dict(factor=str(f),multiplicity=int(e),monomials=len(f))for f,e in V]))
  for p0 in (2,3,5):
   if p0==5:continue
   U=Counter()
   for v in product(range(p0),repeat=8):
    H0=(np.einsum('i,ijk->jk',v,W)%p0).astype(np.int64)
    r=nmod_mat(8,8,H0.reshape(-1).tolist(),p0).rank();U[r]+=1
   print('hist',p0,sorted(U.items()),flush=True)
  Path('scout-D995-DPS48-exceptional-residual-det.json').write_text(json.dumps(dict(dets=P,support_coords=C),indent=2)+'\n')
if __name__=='__main__':main()
