#!/usr/bin/env python3
"""Check all ten full tangent classes over Q by writing each displacement as an exact gauge."""
from pathlib import Path
import numpy as np,json,hashlib
from flint import fmpq as Q,fmpq_mat,nmod_mat
from verify_D873_DPS48_full_tangent import raw,gauge,mod

def main():
 P=Path('verify-D997-DPS48-generic-torus-involution.json')
 R=Path('verify-D873-DPS48-full-tangent.json')
 D=json.loads(P.read_bytes());T,ds,J=raw()
 X=T.reshape(48,3,4,4).astype(np.int64)
 G=[np.array([[int(v.replace('x*y','1'))for v in r]for r in W],np.int64)for W in D['exact_projector_twists']]
 for A in G:assert np.array_equal(A@A,np.eye(4,dtype=np.int64))
 p=D['permutation']+D['core_permutation_at_base']
 assert len(p)==len(set(p))==48 and all(p[p[i]]==i and p[i]!=i for i in range(48))
 s=[]
 for i in range(48):
  U=[]
  for a in range(3):
   W=G[a]@X[i,a]@G[(a+1)%3]
   B=X[p[i],a]
   j=next(j for j in range(16)if B.flat[j])
   u=Q(int(W.flat[j]),int(B.flat[j]));assert u
   assert all(int(x)==u*int(y)for x,y in zip(W.flat,B.flat))
   U.append(u)
  assert U[0]*U[1]*U[2]==1
  s.append(U)
 A0=gauge(T)
 R0,n=mod(A0.T.copy()%1009,1009).rref();assert n==141
 I=[next(i for i in range(144)if R0[j,i])for j in range(n)]
 A=A0[I];B,n=mod(A%1009,1009).rref();assert n==141
 cols=[next(j for j in range(2304)if B[i,j])for i in range(141)]
 F=fmpq_mat(141,2304,A.reshape(-1).tolist())
 inv=fmpq_mat(141,141,A[:,cols].reshape(-1).tolist()).inv()
 y=json.loads(R.read_bytes())['tangent_basis'];K=np.zeros((10,2304),np.int64)
 for j,L in enumerate(y):
  for i,q in L:K[j,i]=q
 assert not np.any(K@J.astype(np.int64)) and not np.any(A@J.astype(np.int64))
 B=K.reshape(10,48,3,4,4)
 V=np.empty(B.shape,object)
 for j in range(10):
  for i in range(48):
   for a in range(3):
    W=G[a]@B[j,i,a]@G[(a+1)%3]
    for k,u in enumerate(W.flat):V[j,p[i],a].flat[k]=Q(int(u))/s[i][a]
 Z=V.reshape(10,2304)-K.astype(object)
 L=fmpq_mat(10,141,list(Z[:,cols].flat))*inv
 assert L*F==fmpq_mat(10,2304,list(Z.flat))
 E=dict(source_involution_pin=hashlib.sha256(P.read_bytes()).hexdigest(),
     tangent_pin=hashlib.sha256(R.read_bytes()).hexdigest(),all_transformed_atom_ratios_exact=144,
     fixed_point_free_pairs=24,tangent_dimension=151,essential_dimension=10,
     gauge_indices=I,gauge_pivots=cols,exact_ten_gauge_difference_matrix=[
       [[i,str(L[j,i])]for i in range(141)if L[j,i]]for j in range(10)])
 s=json.dumps(E,indent=2)+'\n';f=Path('verify-D1012-DPS48-full-tangent-pairing-exact.json');f.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),[len(v)for v in E['exact_ten_gauge_difference_matrix']],flush=True)
if __name__=='__main__':main()
