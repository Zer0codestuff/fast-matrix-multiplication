#!/usr/bin/env python3
"""Specialize the generic paired-core involution and test its binary norm image."""
from pathlib import Path
import numpy as np,json
from flint import fmpq as Q,fmpq_poly,nmod_mat,fmpq_mat
from verify_D948_DPS48_explicit_palette_torus import model

def obj(it,shape):
 A=np.empty(shape,object)
 for k,x in enumerate(it):A.flat[k]=x
 return A
def mat(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def R(A):return np.array(A.tolist(),np.int64)
def main():
 t=fmpq_poly([0,1]);D=(1+t)**2
 W=[[[0,0,0,1],[0,0,1,0],[0,D,0,0],[D,0,0,0]],
    [[0,0,0,D],[0,0,-D,0],[0,-1,0,0],[1,0,0,0]],
    [[0,D,0,0],[1,0,0,0],[0,0,0,D],[0,0,1,0]]]
 P=model()
 E=json.loads(Path('verify-D961-DPS48-universal-binary-residual.json').read_bytes())
 F=[]
 for a,(c,rev,sign,_,_,_) in enumerate(P):
  l=np.array(sign,object);e=np.array([int(h==c[0])*sign[h]for h in range(4)],object)
  B=np.outer(e,l);I=np.eye(4,dtype=np.int64)
  G=obj((int(i)*t+int(b)*(1-t)for i,b in zip(I.flat,B.flat)),(4,4))
  H=obj((int(i)+int(b)*(t-1)for i,b in zip(I.flat,B.flat)),(4,4))
  X=obj((x if isinstance(x,fmpq_poly)else fmpq_poly([x])for r in W[a]for x in r),(4,4))
  Z=(H.T@X@G.T if rev else G@X@H)
  assert all(not x[0]for x in Z.flat)
  S=np.array([int(x[1])%2 for x in Z.flat],np.int64).reshape(4,4)
  assert mat(S).rank()==4
  print('Glim',a,S.tolist(),'conjugate rank',mat((S+np.eye(4,dtype=np.int64))%2).rank(),flush=True)
  F.append(S)
 T=np.zeros(4096,np.int64)
 for i,v in E['full_integral_nonzero_residual']:T[i]=v
 T=T.reshape(16,16,16)%2; C=E['binary_concise_axes']
 Z=T[np.ix_(*C)]
 M=[]
 for a in range(3):
  B,k=mat(T.swapaxes(0,a).reshape(16,-1).T.copy()).rref();assert k==8
  W=R(B)[:8]
  U=(F[a]@W.reshape(8,4,4)@R(mat(F[(a+1)%3]).inv())%2).reshape(8,16)
  K=U[:,C[a]]
  assert np.array_equal(K@W%2,U)
  M.append(K)
  print('support involution rank',a,mat((K+np.eye(8,dtype=np.int64))%2).rank(),flush=True)
 X=np.einsum('ia,jb,kc->ijkabc',*M).reshape(512,512)%2
 J=np.eye(512,dtype=np.int64)
 assert np.array_equal(Z.reshape(-1)@X%2,Z.reshape(-1))
 B=(X+J)%2
 r=mat(B.copy()).rank()
 u=mat(np.vstack((B,Z.reshape(-1)))).rank()
 print('binary norm rank',r,'augmented',u,flush=True)
 ret=dict(projective_limits_binary=[g.tolist()for g in F],ordinary_mode_actions=[g.tolist()for g in M],rank_of_norm=r,
    rank_augmented_with_target=u,generic_source='D997',binary_support_source='D961')
 P0=Path('scout-D998-DPS48-binary-involution-norm.json');P0.write_text(json.dumps(ret,indent=2)+'\n')
if __name__=='__main__':main()
