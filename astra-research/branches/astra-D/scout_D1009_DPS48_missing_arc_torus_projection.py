#!/usr/bin/env python3
from pathlib import Path
import numpy as np,json
from flint import fmpq as Q,fmpq_poly
from verify_D948_DPS48_explicit_palette_torus import model

def normalize(a,b):
 c=a.gcd(b);a//=c;b//=c
 x=b.leading_coefficient()
 return a/x,b/x
def main():
 P=model()
 E=json.loads(Path('verify-D922-DPS48-missing-profile-arc.json').read_bytes())['factors']
 Z=np.empty((48,3,4,4),object)
 for q in E:
  a,i=q['axis'],q['slot']
  for j,v in enumerate(q['num']):Z[i,a].flat[j]=fmpq_poly(list(map(Q,v)))
 def ray(M,com):
  if com:M=M.T
  return next(r for r in M if any(v[0]for v in r))
 L=[]
 for a,(cyc,rev,sign,ea,da,PP) in enumerate(P):
  V=[ray(X,True)for X in Z[:32,a]]
  U=[ray(X,False)for X in Z[:32,(a-1)%3]]
  F,S=(V,U)if rev else (U,V)
  PP0={k:S[i]for i,k in enumerate(ea)};G={r[1]:F[j]for j,r in enumerate(da)if r[0]=='frame'}
  R=[]
  for k in range(4):
   i,j=cyc[k],cyc[(k+1)%4]
   u,v=PP0[k,0],PP0[k,1]
   L0=sum(u*G[i]);L1=sum(v*G[j]);M0=sum(u*G[j]);M1=sum(v*G[i])
   R.append(normalize(L0*L1,M0*M1))
  assert R[0]==R[2] and R[1]==R[3],(a, R)
  print('vertex',a,[[str(v)for v in T]for T in R[:2]],flush=True)
  L.append([[str(v)for v in T]for T in R[:2]])
 Path('scout-D1009-DPS48-missing-arc-torus-projection.json').write_text(json.dumps(L,indent=2)+'\n')
if __name__=='__main__':main()
