#!/usr/bin/env python3
"""Certify a smooth generic point on an exact 197-dimensional one-sided family."""
import json,hashlib
from pathlib import Path
from itertools import product
import numpy as np
from flint import fmpz_mat
from verify_D873_DPS48_full_tangent import mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import gauged,transform,make

def gauges(X,Y,Q):
 L=[]
 Q=Q.reshape(49,3,4,4)
 for h,k in product(range(49),range(2)):
  G=np.zeros_like(Q);G[h,k]=Q[h,k];G[h,2]=-Q[h,2];L.append(G.ravel())
 for i,a,e,f in product(range(7),range(3),range(2),range(2)):
  E=np.eye(4,dtype=np.int64)[2*e+f].reshape(2,2)
  G=np.zeros_like(Q)
  G[7*i:7*i+7,a]=[np.kron(X[i,a],E@Y[i,j,a])for j in range(7)]
  G[7*i:7*i+7,(a-1)%3]=[np.kron(X[i,(a-1)%3],-Y[i,j,(a-1)%3]@E)for j in range(7)]
  L.append(G.ravel())
 for a,e,f in product(range(3),range(4),range(4)):
  E=np.eye(16,dtype=np.int64)[4*e+f].reshape(4,4)
  G=np.zeros_like(Q);G[:,a]=E@Q[:,a];G[:,(a-1)%3]=-Q[:,(a-1)%3]@E
  L.append(G.ravel())
 return np.stack(L)
def mdet(A,p,exact=False):
 X,r=mod(A%p,p).rref()
 aa=[next(i for i in range(A.shape[1])if X[j,i])for j in range(r)]
 X,r0=mod(A[:,aa].T%p,p).rref();assert r0==r
 bb=[next(i for i in range(A.shape[0])if X[j,i])for j in range(r)]
 Y=A[np.ix_(bb,aa)]
 d=int(mod(Y%p,p).det());assert d
 integer=str(fmpz_mat(Y.tolist()).det())if exact else None
 return dict(order=r,prime=p,det_residue=d,exact_determinant=integer,row_indices=bb,column_indices=aa)
def main():
 X,_=standard();X=X.reshape(7,3,2,2);Y,T=gauged(X);Q=transform(X,Y)
 E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=1
 assert np.array_equal(E,np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2)))
 J=make(Q)
 G=gauges(X,Y,Q)
 assert not np.any(G@J)
 g=mdet(G,2,True);assert g['order']==197
 print('family',g['exact_determinant'],flush=True)
 x=mdet(J,1009,False);assert x['order']==2155
 print('full',x['exact_determinant'],flush=True)
 # Opposite fiber example: nongeneric but one degree witness.
 D=X.repeat(1,axis=0)
 V=np.repeat(X[None],7,axis=0)
 T0=np.array([[0,1],[1,0]],np.int64)
 for i in (1,2):V[i,:,0]=T0@V[i,:,0];V[i,:,2]=V[i,:,2]@T0
 Q=transform(X,V).reshape(7,7,3,4,4).transpose(1,0,2,3,4)
 assert np.array_equal(E,np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2)))
 Z1=Q[1,:,0].transpose(1,0,2).reshape(4,28)
 d=mdet(Z1,2,True);assert d['order']==4
 O=dict(tensor_exact=4096,full_vars=2352,one_sided_dimension=197,family_minor=g,jacobian_minor=x,
        distinct_component_minor=d,fixture_vertex_gauges=T)
 f=Path('verify-D1080-Strassen-square-two-irreducible-components.json')
 s=json.dumps(O,separators=(',',':'))+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
