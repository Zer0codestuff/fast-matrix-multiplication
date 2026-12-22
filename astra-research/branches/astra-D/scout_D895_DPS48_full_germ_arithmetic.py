#!/usr/bin/env python3
"""Numerical falsification probe only: exact-gauge-slice IFT containing chart."""
from pathlib import Path
import numpy as np,json
from scipy.linalg import solve
from flint import nmod_mat
from verify_D873_DPS48_full_tangent import raw

def main():
 P=Path('verify-D875-DPS48-full-exact-second-order.json')
 TT,ds,J0=raw();T=TT.reshape(-1).astype(float);J=J0.T
 z=json.loads(P.read_text())
 S=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_text())
 free=z['chart_free_tensor_coordinates'];g0=set(S['gauge_pivot_coordinates']);U=[j for j in range(2304)if j not in g0|set(free)]
 J=J[:,U].astype(np.int64)
 M=nmod_mat(len(U),4096,(J.T%1009).reshape(-1).tolist(),1009)
 L,n=M.rref();assert n==2153
 I=[next(i for i in range(4096)if L[j,i])for j in range(n)]
 print('ready minor',len(I),flush=True)
 M=[];H=[]
 for d,K in [(M,S['tangent_basis']),(H,z['second_order_coeffs'])]:
  for L0 in K:
   U0=np.zeros(2304)
   for i,v in L0:U0[i]=v
   d.append(U0)
 M=np.stack(M);H=np.stack(H)/z['second_order_common_denominator']
 mm=z['exact_second_order_monomials']
 E=np.einsum('ti,tj,tk->ijk',*TT.transpose(1,0,2)).reshape(-1)
 I0=[tuple(int(v)for v in np.unravel_index(i,(16,16,16)))for i in I]
 I1=np.array(I0,dtype=np.intp).T
 cidx=np.array(U,np.intp)
 owner=cidx//48;leg=cidx%48//16;di=cidx%16
 def jac(A):
  C=np.zeros((len(I),len(U)),float)
  for a in range(3):
   ii=np.flatnonzero(leg==a);ts=owner[ii]
   b=(a+1)%3;c=(a+2)%3
   C[:,ii]=(I1[a,:,None]==di[ii][None,:]) * A[ts,b,:][:,I1[b]].T * A[ts,c,:][:,I1[c]].T
  return C
 U0=np.array(U,np.intp)
 rng=np.random.default_rng(815787)
 KK=np.array(json.loads(Path('scout-D885-DPS48-profile-second-order.json').read_text())['kernel'])
 for typ in ['full','rank-profile-linear','full','rank-profile-linear']:
  a=rng.integers(-2,3,(10 if typ=='full'else 7))
  h=a if typ=='full'else KK@a
  h=h/(16*np.max(np.abs(h@M)));X=T+h@M+np.array([h[i]*h[j]for i,j in mm])@H
  for k in range(8):
   A=X.reshape(48,3,16)
   C=np.einsum('ti,tj,tk->ijk',*A.transpose(1,0,2)).reshape(-1)-E
   if np.max(np.abs(C[I]))<3e-13:break
   R=solve(jac(A),-C[I],assume_a='gen',check_finite=False)
   X[U0]+=R
  C=np.einsum('ti,tj,tk->ijk',*X.reshape(48,3,16).transpose(1,0,2)).reshape(-1)-E
  A=X.reshape(48,3,4,4)/np.array(ds).reshape(1,3,1,1)
  def tr(i,j,k):return np.trace(A[i,0]@A[j,1]@A[k,2])
  f=sum(tr(32,32,k)*tr(k,k,32)for k in (37,41));g=tr(42,32,32)*tr(32,42,42)
  v=f*(f-1)*g-(2*f-1)**2
  print(typ,'iter',k,'full-resid',abs(C).max(),'arith-poly',v,'f,g',f,g,flush=True)
if __name__=='__main__':main()
