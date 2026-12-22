#!/usr/bin/env python3
"""Six-slot trace word contractions over the entire 5D spliced family.

Each local product is a polynomial in that vertex's variables; exact row-span
compression verifies the tensor-product polynomial without random evaluations.
"""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import lcm
import numpy as np
from sympy import QQ
from sympy.polys.rings import ring
from flint import nmod_mat,fmpz_mat
import json,hashlib
from functools import lru_cache

R,x,y=ring("x,y",QQ)
p=1009
B=Path('verify-D887-DPS48-five-parameter-splice.json')
Z=json.loads(B.read_bytes());r=Z['channels_per_slot'];start=np.cumsum([0]+r)[:-1]
Den=[sum(c*x**a*y**b for (a,b),c in d) for d in Z['denominators']]
def tape(t):
 M=[[R.zero]*4 for _ in range(64)]
 for (a,b),L in t:
  s=x**a*y**b
  for i,q in L:M[i//4][i%4]+=q*s
 return M
T=[(tape(A['L_channels']),tape(A['R_channels'])) for A in Z['local_vertex_tapes']]
Sc=[A['scale'] for A in Z['local_vertex_tapes']]
@lru_cache(None)
def loc(a,i,u,j,v):
    L,N=T[a];return sum(L[start[i]+u][h]*N[start[j]+v][h]for h in range(4))

def exact_column_splice(left,right,expected):
 H=[];sizes=[]
 channels=[list(product(*(range(r[i])for i in L)))for L in (left,right)]
 for a in range(3):
  b=(a-1)%3
  ch=[]
  for u,v in product(*channels):
   ch.append(loc(a,left[a],u[a],left[b],u[b])*loc(a,right[a],v[a],right[b],v[b]))
  numerator,denominator=(expected if a==0 else (R.one,R.one))
  target=(numerator*(Den[a]*Sc[a])**4).exquo(denominator)
  ch.append((-1 if a==2 else 1)*target)
  ix=sorted(set().union(*(set(f) for f in ch)))
  scale=lcm(*(int(v.denominator) for w in ch for v in w.values()))
  M=np.array([[int(w.get(k,0)*scale) for w in ch]for k in ix],np.int64)
  E=nmod_mat(len(ch),len(ix),(M.T%p).reshape(-1).tolist(),p)
  J,rank=E.rref();rows=[next(j for j in range(len(ix))if J[i,j])for i in range(rank)]
  basis=M[rows]
  L=fmpz_mat(*basis.shape,basis.reshape(-1).tolist())
  K,n=L.nullspace();assert n==len(ch)-rank
  assert (fmpz_mat(*M.shape,M.reshape(-1).tolist())*K).is_zero()
  H.append(basis);sizes.append([len(ix),rank])
 if any(not len(a)for a in H):return {'local_monomial_and_rank':sizes,'checks':0}
 bb=len(ch)*np.prod([int(np.max(np.abs(M)))for M in H],dtype=object)
 assert bb<2**62
 for a in H[0]:
  for b in H[1]:
   assert not any(H[2]@(a*b))
 return dict(local_monomial_and_rank=sizes,checks=np.prod([len(M)for M in H]).item(),absolute_bound=int(bb))

if __name__=='__main__':
 a=(x-2*y+1)/2;b=(x+2*y+1)/2
 S=[((32,32,37),(37,37,32),(a*a,a+b)),
    ((32,32,41),(41,41,32),(a*b,a+b)),
    ((42,32,32),(32,42,42),((2*a-1)**2,a*(a-1)))]
 out=[]
 for U,V,pair in S:
  res=exact_column_splice(U,V,pair)
  out.append(dict(first=U,second=V,numerator=str(pair[0]),denominator=str(pair[1]),**res))
  print(out[-1],flush=True)
 doc=dict(input_sha=hashlib.sha256(B.read_bytes()).hexdigest(),all_exact=out,
          obstruction="If all 48 summand tensors are integral over Z_2, the first two polynomials' sum a is Z_2; the third then has v2 < 0 since a(a-1) is even and (2a-1)^2 odd.")
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D892-DPS48-five-parameter-2adic-obstruction.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
