#!/usr/bin/env python3
"""Independent unimodular inner-leaf gauge minimization with exact rank336 replay."""
from itertools import product
from pathlib import Path
import numpy as np,json,hashlib
from math import gcd

def main():
 P=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json');X=json.loads(P.read_text())
 Z=np.array(X['term_factors'],np.int64).reshape(48,7,3,64)
 # A factor matrix at each inner leaf in cyclic trace ordering.
 U=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64).reshape(7,2,2)
 V=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64).reshape(7,2,2)
 W=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64).reshape(7,2,2).transpose(0,2,1)
 H=np.stack((U,V,W))
 M=[]
 for a,b,c,d in product(range(-2,3),repeat=4):
   if abs(a*d-b*c)!=1 or next(z for z in (a,b,c,d)if z)<0:continue
   M.append((a,b,c,d))
 D=np.array(M,np.int64).reshape(-1,2,2);n=len(D)
 G=np.array([[[d,-b],[-c,a]]for a,b,c,d in M],np.int64);G*=np.array([a*d-b*c for a,b,c,d in M],np.int64).reshape(-1,1,1)
 eye=M.index((1,0,0,1))
 A=np.empty((3,n,n,7,4),np.int64)
 for ax in range(3):A[ax]=(D[:,None,None]@H[ax,None,None]@G[None,:,None]).reshape(n,n,7,4)
 T=json.loads(Path('verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json').read_text())
 R=np.array([z['integer_primitive_outer_maps']for z in T['all_primitive_outer_map_contents']],np.int64)
 # U,V contraction use factor row; output W use column of ordinary W.
 order=np.array([8*(2*i+r)+2*j+s for i,j,r,s in product(range(4),range(4),range(2),range(2))])
 Q=np.empty_like(Z);stats=[]
 for h in range(48):
   P0=[];B=[];N=[]
   for a in range(3):
      Aa=A[a]
      if a<2:Y=np.einsum('tku,buq->tkbq',Aa.reshape(n*n,7,4),R[h,a]).reshape(n,n,7,64)
      else:
        Aa=Aa.reshape(n*n,7,2,2).transpose(0,1,3,2).reshape(n*n,7,4)
        Y=np.einsum('bqu,tku->tkbq',R[h,a],Aa).reshape(n,n,7,64)
      d=np.gcd.reduce(np.abs(Y),axis=3)
      assert np.all(d)
      B.append(np.max(np.abs(Y),axis=(2,3)))
      N.append(np.sum(np.abs(Y)>1,axis=(2,3)))
      P0.append(Y)
   F=np.maximum(np.maximum(B[0][:,:,None],B[1][None,:,:]),B[2].T[:,None,:])
   # All-ring ternary target: jointly minimize max integer coefficient.
   L=N[0][:,:,None]+N[1][None,:,:]+N[2].T[:,None,:]
   Y=F*3000+L;a,b,c=map(int,np.unravel_index(Y.argmin(),Y.shape))
   old=(int(F[eye,eye,eye]),int(L[eye,eye,eye]));new=(int(F[a,b,c]),int(L[a,b,c]))
   rows=np.stack((P0[0][a,b],P0[1][b,c],P0[2][c,a]),axis=1)
   Q[h,:,:][:,:,order]=rows
   stats.append(dict(slot=h,base=old,improved=new,gauges=[M[a],M[b],M[c]]))
   print(h,old,new,flush=True)
 O=Q.reshape(336,3,64);assert np.all(np.any(O,axis=2))
 R=np.einsum('ti,tj,tk->ijk',*O.transpose(1,0,2))
 E=np.zeros((64,64,64),np.int64)
 for a,b,c in product(range(8),repeat=3):E[8*a+b,8*b+c,8*a+c]=1
 assert np.array_equal(R,E)
 z=dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),stage_palette_size=n,
     best_max=int(np.abs(O).max()),nonternary_nonzero=int(np.sum(np.abs(O)>1)),nonzero=int(np.count_nonzero(O)),
     slots=stats,all_262144_coefficients_exact=True,term_factors=O.tolist())
 f=Path('verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json');s=json.dumps(z,separators=(',',':'))+'\n';f.write_text(s)
 print(f,hashlib.sha256(s.encode()).hexdigest(),z['best_max'],z['nonternary_nonzero'],z['nonzero'],flush=True)
if __name__=='__main__':main()
