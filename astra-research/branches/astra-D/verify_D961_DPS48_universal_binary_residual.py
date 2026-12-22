#!/usr/bin/env python3
"""Compute the common residual of every 2-integral exterior incidence-torus representative."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import product
from flint import fmpq as Q,fmpq_poly,nmod_mat

def nm(A,p):return nmod_mat(*A.shape,A.reshape(-1).tolist(),p)
def main():
 E=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_bytes())['axes']
 P=[];units=[]
 for a in range(3):
  C=[]
  for q in E[a]['slot_limits']:
   d=fmpq_poly([Q(w)for w in q['den']])(1)
   A=[fmpq_poly([Q(w)for w in v])(1)/d for v in q['num']]
   assert all(f.denominator==1 for f in A)
   C.append(A)
  X=np.array(C,np.int64).reshape(32,4,4)
  Y=(X[:,None]@X[None]).reshape(-1,16).T
  B,n=nm(Y.copy()%2,2).rref();assert n==16
  I=[next(i for i in range(1024)if B[j,i])for j in range(16)]
  U=np.array(Y[:,I])
  units.append(dict(vertex=a,pairs=[list(divmod(i,32))for i in I],basis_rank_mod2=n))
  P.append(np.array([np.eye(4,dtype=np.int64),*X]))
 P[0][1:]*=-1
 T=np.einsum('hij,hkl,hmn->ilknmj',*P).reshape(16,16,16)
 assert int(np.max(np.abs(T)))==4
 C=[]
 for a in range(3):
  Z=T.swapaxes(0,a).reshape(16,256).T.copy()
  H,n=nm(Z%2,2).rref();assert n==8
  C.append([next(j for j in range(16)if H[i,j])for i in range(n)])
 W=T[np.ix_(*C)]%2
 hist=[]
 for a in range(3):
  X=W.swapaxes(0,a).reshape(8,8,8).copy();count=[0]*9
  for x in range(1,256):
   H=np.einsum('i,ijk->jk',np.array([x>>j&1 for j in range(8)]),X)%2
   r=nm(H,2).rank();count[r]+=1
  hist.append(count)
 print('binary rank histograms',hist,flush=True)
 O=dict(source='D956 exceptional exterior in canonical three gauges at r=1',external_words_unit_basis=units,
     full_integral_residual_shape=[16,16,16],full_integral_nonzero_residual=[[int(i),int(v)]for i,v in enumerate(T.flat)if v],
     binary_tucker_ranks=[8,8,8],binary_concise_axes=C,binary_concise_support=[[int(i),int(j),int(k)]for i,j,k in np.argwhere(W)],
     all_nonzero_255_binary_contraction_rank_histograms=hist)
 f=Path('verify-D961-DPS48-universal-binary-residual.json')
 s=json.dumps(O,indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
