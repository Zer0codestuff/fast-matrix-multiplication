#!/usr/bin/env python3
"""Certify rank135 of physical gauges modulo leafwise inner/outer tangent changes."""
from itertools import product
from pathlib import Path
import numpy as np,json,hashlib
from verify_D873_DPS48_full_tangent import raw,mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
def get_projection(x,p):
 j=next(i for i,v in enumerate(x)if v%p)
 I=np.arange(len(x));keep=I[I!=j]
 R=np.eye(len(x),dtype=np.int64)[keep]
 R[:,j]=-x[keep]*pow(int(x[j])%p,-1,p)%p
 assert not np.any((R@x)%p)
 return R
def main():
 P=1009;X,_,_=raw();Y,_=standard()
 X=X.reshape(48,3,4,4);Y=Y.reshape(7,3,2,2)
 fact0=[[get_projection(A.reshape(-1),P)for A in U]for U in X]
 fact1=[[get_projection(A.reshape(-1),P)for A in U]for U in Y]
 G=np.zeros((48,7,3,45,192),np.int16)
 E=np.eye(64,dtype=np.int64).reshape(64,8,8)
 for t,i,a in product(range(48),range(7),range(3)):
  M=np.kron(X[t,a],Y[i,a])
  a1=(a+1)%3
  def L(W):return W.reshape(-1,4,2,4,2).transpose(0,1,3,2,4).reshape(-1,16,4)
  def Q(H):return (fact0[t][a]@L(H)@fact1[i][a].T).reshape(64,45).T%P
  G[t,i,a,:,64*a:64*a+64]=Q(E@M)
  G[t,i,a,:,64*a1:64*a1+64]=Q(-M@E)
 H=G.reshape(-1,192)
 L,r=mod(H,P).rref();assert r==135
 x=[next(k for k in range(192)if L[j,k])for j in range(r)]
 L,s=mod(H[:,x].T,P).rref();assert s==135
 y=[next(k for k in range(len(H))if L[j,k])for j in range(s)]
 d=int(mod(H[np.ix_(y,x)],P).det());assert d
 O=dict(exact_rank=r,minor_modulus=P,minor_residue=d,minor_variables=x,minor_equations=y)
 f=Path('verify-D1068-DPS48-Kronecker-entangled-physical-tangent.json')
 J=json.dumps(O,indent=2)+'\n';f.write_text(J)
 print(r,d,hashlib.sha256(J.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
