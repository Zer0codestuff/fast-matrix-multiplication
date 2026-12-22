#!/usr/bin/env python3
"""Replay each even-gauge curve stabilizer and its commuting projector decomposition."""
from pathlib import Path
from flint import fmpq,fmpq_poly
from sympy import Matrix
from itertools import product,combinations_with_replacement
from verify_D873_DPS48_full_tangent import raw
import json,hashlib,numpy as np

def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json');z=json.loads(P.read_bytes())
 J=Path('scout-D899-DPS48-full-core-symmetry.json');w=json.loads(J.read_bytes())
 C=Path('verify-D907-DPS48-core-stability-coefficients.json');c=json.loads(C.read_bytes())
 T0,ds,_=raw();T0=T0.reshape(48,3,4,4)
 H=np.empty((48,3,4,4),dtype=object)
 D=[[None]*3 for _ in range(48)]
 for i,a in product(range(32),range(3)):
  D[i][a]=fmpq_poly([ds[a]])
  for k,v in enumerate(T0[i,a].flat):H[i,a].flat[k]=fmpq_poly([int(v)])
 for L in z['factors']:
  i,a=L['slot'],L['axis'];D[i][a]=fmpq_poly(list(map(fmpq,L['denominator'])))*ds[a]
  for k,v in enumerate(L['numerators']):H[i,a].flat[k]=fmpq_poly(list(map(fmpq,v)))
 S=[v for v in w['subgroup_matrices'] if not v['reflect']]
 P0=[]
 n=0
 for a in range(3):
  B=[Matrix(4,4,x)for x in c['axes_spd_spectral_projects'][a]]
  assert sum(B,Matrix.zeros(4))==Matrix.eye(4) and all(A==A.T and A*A==A and A.rank()>=1 for A in B)
  assert all(B[i]*B[j]==Matrix.zeros(4)for i,j in product(range(len(B)),repeat=2)if i!=j)
  G=[Matrix(4,4,x['gauges'][a])for x in S]
  assert all(U.T*U==(U.T*U)[0,0]*Matrix.eye(4)for U in G)
  assert all(U*A==A*U for U,A in product(G,B))
  Q=[]
  for i,j in combinations_with_replacement(range(4),2):
   E=Matrix.zeros(4);E[i,j]=E[j,i]=1
   Q.append([x for k in G for x in k*E-E*k])
  assert 10-Matrix(Q).rank()==len(B)
 for s in S:
  assert s['axes']==[0,1,2]
  G=[Matrix(4,4,x)for x in s['gauges']]
  A=[np.array([fmpq(str(u))for u in M],object).reshape(4,4)for M in G]
  B=[np.array([fmpq(str(u))for u in M.inv()],object).reshape(4,4)for M in G]
  for i,j in enumerate(s['permutation']):
   i+=32;j+=32
   r=list(map(fmpq,s['scales'][i-32]));assert r[0]*r[1]*r[2]==1
   for a in range(3):
    K=A[a]@H[i,a]@B[(a+1)%3]
    assert all(x*D[j][a]==y*D[i][a]*r[a]for x,y in zip(K.flat,H[j,a].flat));n+=16
 doc=dict(arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),coefficient_sha=hashlib.sha256(C.read_bytes()).hexdigest(),
     exact_axis_preserving_symmetries=len(S),exact_curve_factor_count=n,commutant_dimensions=[3,2,3],sources='unchanged anchors covered by D893 base replay')
 st=json.dumps(doc,indent=2)+'\n';Path('replay-D909-DPS48-core-even-symmetry.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),doc)
if __name__=='__main__':main()
