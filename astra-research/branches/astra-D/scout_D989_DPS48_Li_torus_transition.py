#!/usr/bin/env python3
from pathlib import Path
import numpy as np,json
from flint import fmpq as Q,fmpq_poly
from verify_D948_DPS48_explicit_palette_torus import model
from verify_D873_DPS48_full_tangent import raw

def main():
 P=model()[1];cyc,rev,sign,ea,da,_=P
 A,B,_=raw();T=A[:32]
 J=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_bytes())['jet_coefficients']
 N=np.zeros((48,32,3),np.int64);N[:,:,0]=A[:,:2,:].reshape(48,32)
 for k in (0,1):
  for i,q in J[k]['entries']:
   N[i//32,i%32,k+1]+=q
 N[:,:,2]+=N[:,:,1];N[:,:,1]+=N[:,:,0]
 Z=np.empty((32,2,4,4),object)
 for i in range(Z.size):Z.flat[i]=fmpq_poly(N[:32].reshape(-1,3)[i].tolist())
 def ray(M,com):
  if com:M=M.T
  return next(r for r in M if any(v[0]for v in r))
 L=[ray(X,True)for X in Z[:,1]]
 C=[ray(X,False)for X in Z[:,0]]
 F,S=(L,C)if rev else (C,L)
 E={k:S[i]for i,k in enumerate(ea)};G={r[1]:F[j]for j,r in enumerate(da)if r[0]=='frame'}
 U=[]
 for k in range(4):
  i,j=cyc[k],cyc[(k+1)%4]
  u,v=E[k,0],E[k,1]
  L0=sum(u*G[i]);L1=sum(v*G[j]);M0=sum(u*G[j]);M1=sum(v*G[i])
  a,b=L0*L1,M0*M1
  c=a.gcd(b);a//=c;b//=c
  U.append([a,b])
 print('all transitions',[[str(x) for x in r]for r in U],flush=True)
 assert all(U[i][0]*U[i+2][1]==U[i][1]*U[i+2][0]for i in range(2))
 print('Li torus coordinates',[[str(x)for x in r]for r in U[:2]],flush=True)
 for a,b in U[:2]:print('N-D',a-b,'degrees',(a.degree(),b.degree()),flush=True)
if __name__=='__main__':main()
