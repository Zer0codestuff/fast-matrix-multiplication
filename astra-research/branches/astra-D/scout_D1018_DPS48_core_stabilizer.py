#!/usr/bin/env python3
"""Check whether all four essential fixed-core directions are integrated by its linear tensor stabilizer."""
from pathlib import Path
import numpy as np,json
from verify_D873_DPS48_full_tangent import raw,mod
from itertools import product
from flint import nmod_mat

def piv(A,p):
    R,n=mod(np.array(A,dtype=np.int64)%p,p).rref()
    return [next(i for i in range(A.shape[1])if R[j,i])for j in range(n)]
def inv(A,p):
    a=mod(A%p,p).inv();return np.array(a.entries(),np.int64).reshape(A.shape)
def get(p):
    T,ds,J=raw();T=T[32:].astype(np.int64)
    M=[];Ls=[]
    for a in range(3):
      A=T[:,a,:].T%p
      cols=piv(A,p);rows=piv(A[:,cols].T,p)
      E=A[:,cols];C=(inv(E[rows],p) @ A[rows])%p
      assert np.array_equal(E@C%p,A)
      M.append(C.T);Ls.append(E)
    return np.stack(M,axis=1),Ls
def main():
 P=1009;T,Ls=get(P)
 E=np.einsum('ti,tj,tk->ijk',*T.transpose(1,0,2))%P
 G=np.zeros((192,512),np.int64)
 for a in range(3):
   for j,k in product(range(8),repeat=2):
      Q=np.zeros((8,)*3,np.int64);Q0=Q.swapaxes(0,a);E0=E.swapaxes(0,a);Q0[j]=E0[k]
      G[64*a+8*j+k]=Q.reshape(-1)
 z,n=mod(G.T,P).nullspace()
 X=np.array(z.entries(),np.int64).reshape(192,192).T[:n].reshape(n,3,8,8)
 V= [np.einsum('aij,taj->tai',v,T).reshape(-1)%P for v in X]
 S=[]
 for t,a in product(range(16),range(2)):
   v=np.zeros(T.shape,np.int64);v[t,a]=T[t,a];v[t,2]=-T[t,2];S.append(v.reshape(-1))
 ir=mod(np.array(S+V)%P,P).rank()-len(S)
 print('Lie algebra dim',n,'nontrivial on formula',ir,flush=True)
 O=dict(prime=P,residual_Lie_algebra_dimension=n,active_tangent_on_formula=ir)
 Path('scout-D1018-DPS48-core-stabilizer.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
