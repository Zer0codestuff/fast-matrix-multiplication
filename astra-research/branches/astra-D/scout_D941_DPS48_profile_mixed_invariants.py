#!/usr/bin/env python3
from pathlib import Path
from flint import nmod_poly as P
from verify_D873_DPS48_full_tangent import raw
import json,numpy as np
from itertools import product

def main():
 import sys
 E=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'scout-D939-DPS48-gauged-profile-core-jets-p1009-f1.json').read_bytes())['trials'][0]
 p=E['prime'];d=int(np.prod(raw()[1]));N=E['orders_verified']+1
 Q=np.empty(768,object);M=E['jet_coefficients']
 for j,z in enumerate(zip(*M)):Q[j]=P(list(z),p)
 A=Q.reshape(16,3,4,4)
 def tr(i,j,k):
  return (sum(A[i,0,a,b]*A[j,1,b,c]*A[k,2,c,a] for a,b,c in product(range(4),repeat=3))*pow(d,-1,p)).truncate(N)
 def test(k,z):
  a,b=z
  print(k,'first nonzero',min((j for j in range(N)if b[j]),default=None),'const',b[0],'target',a,flush=True)
 f=sum((tr(0,0,k)*tr(k,k,0)).truncate(N)for k in (5,9))
 g=(tr(10,0,0)*tr(0,10,10)).truncate(N)
 H=(f*(f-1)*g-(2*f-1)**2).truncate(N);test('D892',(0,H))
 k0=[(0,j)for j in range(16)if int(tr(0,0,j)[0]*tr(j,j,0)[0])==pow(4,-1,p)]
 for i,j in k0:
  q=(tr(i,i,j)*tr(j,j,i)).truncate(N)
  test((i,j),(pow(4,-1,p),(q-pow(4,-1,p)).truncate(N)))
 # Detect low-order algebraicity in the slope chart via modular linear algebra.
 from flint import nmod_mat
 U=A[0,0,0,3]
 for D in (2,3,4,5):
  J=tuple((U**i).truncate(N)for i in range(D+1))
  found=False
  for e in range((N-3)//(D+1)):
    M=[[(J[k][j-h] if j>=h else 0)for k,h in product(range(D+1),range(e+1))]for j in range(N)]
    C=nmod_mat(N,(D+1)*(e+1),[int(q)for r in M for q in r],p)
    U0,n=C.nullspace()
    if n:
      print('algebraic fit bidegree',(D,e),'orders',N,'nullity',n,flush=True);found=True;break
  if found:break
 else:print('no low algebraic fit',flush=True)
if __name__=='__main__':main()
