#!/usr/bin/env python3
"""Build exact one-variable coefficient polynomial for physical gauge orbit minimization."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from collections import defaultdict, Counter
from sympy import Matrix
from flint import fmpq, fmpq_poly
import hashlib,json,numpy as np
from verify_D873_DPS48_full_tangent import raw

def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json');z=json.loads(P.read_bytes())
 J=Path('scout-D899-DPS48-full-core-symmetry.json');w=json.loads(J.read_bytes())
 T0,ds,_=raw();T0=T0.reshape(48,3,4,4)
 H=np.empty((48,3,4,4),dtype=object)
 D=[[None]*3 for _ in range(48)]
 for i,a in product(range(32),range(3)):
  D[i][a]=fmpq_poly([ds[a]])
  for k,v in enumerate(T0[i,a].flat):H[i,a].flat[k]=fmpq_poly([int(v)])
 for L in z['factors']:
  i,a=L['slot'],L['axis'];D[i][a]=fmpq_poly(list(map(fmpq,L['denominator'])))*ds[a]
  for k,v in enumerate(L['numerators']):H[i,a].flat[k]=fmpq_poly(list(map(fmpq,v)))
 D0=D[32][0]*D[32][1]*D[32][2]
 D0=D0**2
 F=[];spaces=[];dims=[]
 for a in range(3):
  S=[Matrix(4,4,G['gauges'][a])for G in w['subgroup_matrices'] if not G['reflect']]
  assert all(G.T*G==(G.T*G)[0,0]*Matrix.eye(4)for G in S)
  M=[];B=[]
  for i,j in combinations_with_replacement(range(4),2):
   E=Matrix.zeros(4);E[i,j]=E[j,i]=1;B.append(E)
   M.append([x for k in S for x in k*E-E*k])
  W=Matrix(M).T.nullspace()
  C=[sum([d*b for d,b in zip(u,B)],Matrix.zeros(4))for u in W]
  K=sum([2**i*G for i,G in enumerate(C)],Matrix.zeros(4))
  assert len(K.eigenvals())==len(C)
  F.append([])
  for l,m,V in sorted(K.eigenvects(),key=lambda z:z[0]):
   G=Matrix.hstack(*V);P0=G*(G.T*G).inv()*G.T
   F[a].append(np.array([fmpq(str(x))for x in P0],object).reshape(4,4))
  dims.append(len(F[a]));spaces.append([[str(x) for x in P0.flat] for P0 in F[a]])
 def norm(V):return sum(u*u for u in V.flat)
 def square(A,a,b):
  return [[norm(P0@A@P1)for P1 in F[b]]for P0 in F[a]]
 C=defaultdict(fmpq_poly);E=defaultdict(fmpq_poly)
 for i in range(48):
  d=D[i][0]*D[i][1]*D[i][2]
  c=(D0).divmod(d*d) if False else divmod(D0,d*d)
  assert not c[1];m=c[0]
  P0=[square(H[i,j],j,(j+1)%3)for j in range(3)]
  for a,b,c,d,e,f in product(*(range(dims[j])for j in [0,1,1,2,2,0])):
   r=[0]*sum(dims);offs=[0,dims[0],dims[0]+dims[1]]
   for k,v in enumerate([(a,f),(c,b),(e,d)]):
    r[offs[k]+v[0]]+=1;r[offs[k]+v[1]]-=1
   C[tuple(r)]+=P0[0][a][b]*P0[1][c][d]*P0[2][e][f]*m
  PH=square(H[i,0]@H[i,1],0,2)
  for a,b,c,d in product(*(range(dims[j])for j in [0,2,2,0])):
   r=[0]*sum(dims);r[a]+=1;r[d]-=1;r[dims[0]+dims[1]+b]-=1;r[dims[0]+dims[1]+c]+=1
   E[tuple(r)]+=PH[a][b]*P0[2][c][d]*m
 def ser(C):
  return [(r,list(map(str,q.coeffs())))for r,q in sorted(C.items())if q]
 B={k:C[k]+2*E[k]for k in C.keys()|E.keys()}
 for X0,q0 in [(C,512),(B,896)]:
  assert sum(v[0]for v in X0.values())==q0*D0[0]
  for a in range(sum(dims)):assert not sum(v[0]*k[a]for k,v in X0.items())
  L=[(v/v[0],v[0]/D0[0])for v in X0.values()if v and v[0]];K=defaultdict(fmpq)
  for A,b in L:K[tuple(A.coeffs())]+=b
  print(q0,'nonzero counts',sum(bool(v)for v in X0.values()),'unique normalized coeffs',len(K),'base weights denom',__import__('math').lcm(*(int(v.denominator)for v in K.values())),flush=True)
 doc=dict(arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),symmetry_sha=hashlib.sha256(J.read_bytes()).hexdigest(),
     common_denominator=list(map(str,D0.coeffs())),axes_spd_spectral_projects=spaces,C_phi=ser(C),C_phi2psi=ser(B))
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D907-DPS48-core-stability-coefficients.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
