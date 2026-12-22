#!/usr/bin/env python3
"""The persistent DPS torso involution cannot account for the binary residual in paired slots."""
from pathlib import Path
import numpy as np,hashlib,json
from flint import fmpq_mpoly_ctx,nmod_mat
from verify_D948_DPS48_explicit_palette_torus import model

def obj(it,shape):
 A=np.empty(shape,object)
 for k,x in enumerate(it):A.flat[k]=x
 return A
def mat(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def R(A):return np.array(A.tolist(),np.int64)
def main():
 P=model();E=json.loads(Path('verify-D961-DPS48-universal-binary-residual.json').read_bytes())
 F=[]
 S=fmpq_mpoly_ctx.get(('r','t'),'lex');r,t=S.gens()
 D=(1+t)*(1+r*t)
 W=[[[0,0,0,1],[0,0,1,0],[0,D,0,0],[D,0,0,0]],
    [[0,0,0,D],[0,0,-D,0],[0,-1,0,0],[1,0,0,0]],
    [[0,D,0,0],[1,0,0,0],[0,0,0,D],[0,0,1,0]]]
 J=[]
 for a,(c,rev,sign,_,_,_) in enumerate(P):
  l=np.array(sign,object);e=np.array([int(h==c[0])*sign[h]for h in range(4)],object)
  B=np.outer(e,l);I=np.eye(4,dtype=np.int64)
  G=obj((int(i)*t+int(b)*(1-t)for i,b in zip(I.flat,B.flat)),(4,4))
  H=obj((int(i)+int(b)*(t-1)for i,b in zip(I.flat,B.flat)),(4,4))
  X=obj((S.constant(x)if isinstance(x,int)else x for r in W[a]for x in r),(4,4))
  Z=(H.T@X@G.T if rev else G@X@H)
  assert all(f%t==0 for f in Z.flat)
  Y=[(f//t).to_dict()for f in Z.flat]
  assert all(v.denominator==1 for f in Y for v in f.values())
  X=np.array([sum(int(v)for (i,j),v in f.items()if j==0)%2 for f in Y],np.int64).reshape(4,4)
  assert mat(X).rank()==4
  F.append(X)
  J.append([[[list(map(int,k)),str(v)]for k,v in sorted(f.items())]for f in Y])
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
 # Sparse product functional invariant under each action.
 Q0=[[0,1],[0,1],[0]]
 L=np.zeros((3,8),np.int64)
 for a,I in enumerate(Q0):L[a,I]=1
 assert all(np.array_equal(M[a]@L[a]%2,L[a])for a in range(3))
 assert np.einsum('ijk,i,j,k',Z,*L)%2==1
 # Critical: an arbitrary paired atom need not lie inside the Tucker supports.
 # Test an invariant functional of the entire physical 16×16×16 tensor.
 A0=[[0,1,4,5],[0,1],[0]]
 L0=np.zeros((3,16),np.int64)
 I=np.eye(16,dtype=np.int64).reshape(16,4,4)
 for a in range(3):
  L0[a,A0[a]]=1
  X=(F[a]@I@R(mat(F[(a+1)%3]).inv())%2).reshape(16,16)
  assert np.array_equal(X@L0[a]%2,L0[a])
 assert np.einsum('ijk,i,j,k',T,*L0)%2==1
 O0=dict(projector_gauge_integer_polynomials=J,binary_vertex_actions=[x.tolist()for x in F],
    binary_tucker_actions=[x.tolist()for x in M],sparse_invariant_dual_support=Q0,sparse_invariant_ambient_dual_support=A0,
    invariant_dual_value_on_target=1,invariant_dual_value_on_every_norm=0)
 f=Path('verify-D1000-DPS48-binary-free-pair-obstruction.json')
 s=json.dumps(O0,indent=2)+'\n';f.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),Q0,flush=True)
if __name__=='__main__':main()
