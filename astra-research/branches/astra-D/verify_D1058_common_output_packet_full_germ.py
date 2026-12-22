#!/usr/bin/env python3
"""A nonzero full-Brent minor for local block separation in the common-output packet."""
from pathlib import Path
import numpy as np,json,hashlib
from flint import fmpz_mat
from itertools import product
from verify_D873_DPS48_full_tangent import mod
def main():
 A=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64)
 B=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64)
 C=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64)
 D=np.stack((A,B,C[:,[0,2,1,3]]),axis=1).reshape(7,3,2,2)
 G=[]
 for i,a in product(range(7),range(2)):
   X=np.zeros_like(D);X[i,a]=D[i,a];X[i,2]=-D[i,2];G.append(X.reshape(-1))
 for a,x,y in product(range(3),range(2),range(2)):
   E=np.eye(4,dtype=np.int64)[2*x+y].reshape(2,2);X=np.zeros_like(D)
   X[:,a]=E@D[:,a];X[:,(a-1)%3]=-D[:,(a-1)%3]@E
   G.append(X.reshape(-1))
 G=np.stack(G);assert G.shape==(26,84)
 Z=[np.zeros((21,k),np.int64)for k in (12,12,8)]
 T=np.zeros((12,12,8),np.int64)
 for i in range(3):
   Z[0][7*i:7*i+7,4*i:4*i+4]=A
   Z[1][7*i:7*i+7,4*i:4*i+4]=B
   if i!=1:Z[2][7*i:7*i+7,:4]=C
   if i!=0:Z[2][7*i:7*i+7,4:]=C
   for a,b,c in product(range(2),repeat=3):
    if i!=1:T[4*i+2*a+b,4*i+2*b+c,2*a+c]=1
    if i!=0:T[4*i+2*a+b,4*i+2*b+c,4+2*a+c]=1
 assert np.array_equal(T,np.einsum('ti,tj,tk->ijk',*Z))
 J=np.zeros((21,32,12,12,8),np.int64)
 for i in range(21):
   a,b,c=[W[i]for W in Z]
   for k in range(12):J[i,k,k,:,:]=np.outer(b,c);J[i,k+12,:,k,:]=np.outer(a,c)
   for k in range(8):J[i,24+k,:,:,k]=np.outer(a,b)
 J=J.reshape(672,1152)
 def piv(A,p):
   L,r=mod(A%p,p).rref()
   return [next(i for i in range(A.shape[1])if L[j,i])for j in range(r)]
 O=[]
 for p in (2,3,5,1009):
   gx=piv(G,p);gy=piv(G[:,gx].T,p);assert len(gx)==len(gy)==23
   a=piv(J,p);b=piv(J[:,a].T,p);assert len(a)==len(b)==603
   d=int(mod(J[np.ix_(b,a)]%p,p).det());e=int(mod(G[np.ix_(gy,gx)]%p,p).det())
   assert d and e
   di=int(fmpz_mat(J[np.ix_(b,a)].tolist()).det());ei=int(fmpz_mat(G[np.ix_(gy,gx)].tolist()).det())
   assert abs(di)==abs(ei)==1
   O.append(dict(prime=p,full_minor_order=603,determinant_residue=d,exact_determinant=di,full_variables=b,full_equations=a,
      individual_gauge_minor_order=23,gauge_determinant_residue=e,gauge_exact_determinant=ei,gauge_rows=gy,gauge_columns=gx))
   print('prime',p,'rank',len(a),'det',d,flush=True)
 f=Path('verify-D1058-common-output-packet-full-germ.json')
 s=json.dumps(dict(base_21_strassen_triples=True,exact_Brent_coefficients=1152,full_variables=672,
   formal_local_block_separation_dimension=69,certificates=O),indent=2)+'\n';f.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
