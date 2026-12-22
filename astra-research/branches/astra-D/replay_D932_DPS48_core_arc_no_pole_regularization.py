#!/usr/bin/env python3
"""Exact complex-Hermitian gauge obstruction at every divergent third-arc pole."""
from pathlib import Path
from flint import fmpq,fmpq_poly
from sympy import Matrix
from itertools import product
from fractions import Fraction as Q
import hashlib,json,numpy as np

def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json')
 J=Path('scout-D899-DPS48-full-core-symmetry.json')
 U=Path('scout-D932-DPS48-core-arc-pole-gauges.json')
 z=json.loads(P.read_bytes());j=json.loads(J.read_bytes());u=json.loads(U.read_bytes())
 S=[([i+32 for i in v['permutation']],[Matrix(4,4,G)for G in v['gauges']],[[fmpq(w)for w in q]for q in v['scales']])for v in j['subgroup_matrices'] if not v['reflect']]
 count=0;D={};M={}
 for A in z['factors']:
  a,i=A['axis'],A['slot']
  den=fmpq_poly(list(map(fmpq,A['denominator'])))*(1 if a==0 else 4)
  V=np.empty((4,4),dtype=object)
  for j,w in enumerate(A['numerators']):V.flat[j]=fmpq_poly(list(map(fmpq,w)))
  D[i,a]=den;M[i,a]=V
 from verify_D873_DPS48_full_tangent import raw
 T,ds,_=raw()
 for i,a in product(range(32),range(3)):
  D[i,a]=fmpq_poly([ds[a]]);V=np.empty((4,4),object)
  for k,w in enumerate(T[i,a]):V.flat[k]=fmpq_poly([int(w)])
  M[i,a]=V
 for perm,G,ra in S:
  A=[np.array([fmpq(str(u))for u in M],object).reshape(4,4)for M in G]
  B=[np.array([fmpq(str(u))for u in M.inv()],object).reshape(4,4)for M in G]
  for i,j in enumerate(perm):
   r=ra[i];i+=32;assert r[0]*r[1]*r[2]==1
   for a in range(3):
    K0=A[a]@M[i,a]@B[(a+1)%3]
    assert all(x*D[j,a]==y*D[i,a]*r[a]for x,y in zip(K0.flat,M[j,a].flat));count+=16
 spaces=[];Dims=[]
 for a in range(3):
  GG=[v[1][a]for v in S];assert all(G.T*G==(G.T*G)[0,0]*Matrix.eye(4)for G in GG)
  E=[]
  for i,j in product(range(4),repeat=2):
   F=Matrix.zeros(4);F[i,j]=1;E.append([v for G in GG for v in G*F-F*G])
  PP=[Matrix(4,4,a)for a in u['projectors'][a]]
  assert all(P.T==P and P*P==P and P.rank()>0 for P in PP)
  assert len(PP)==16-Matrix(E).rank()
  assert all(P*G==G*P for P,G in product(PP,GG))
  assert all(P*Q==(P if i==j else Matrix.zeros(4))for i,P in enumerate(PP)for j,Q in enumerate(PP))
  assert sum(PP,Matrix.zeros(4))==Matrix.eye(4)
  spaces.append([np.array([fmpq(str(v))for v in P],object).reshape(4,4)for P in PP])
  Dims.append(len(PP))
 offs=[0,Dims[0],Dims[0]+Dims[1]]
 def o(f,g):
  if not f:return 10**6
  i=0
  while True:
   w,r=divmod(f,g)
   if r:return i
   f=w;i+=1
 def vals(g,atom,e):
  V=[]
  for a in range(3):
   R=[]
   for b,c in product(range(Dims[a]),range(Dims[(a+1)%3])):
    F=spaces[a][b]@M[atom,a]@spaces[(a+1)%3][c]
    v=min(o(f,g)for f in F.flat)
    if v>=10**6:continue
    R.append(((b,c),v-o(D[atom,a],g)))
   V.append(R)
  ans=[]
  for (r0,u0),(r1,u1),(r2,u2) in product(*V):
   z=[0]*sum(Dims)
   for a,r in enumerate([r0,r1,r2]):
    z[offs[a]+r[0]]+=1;z[offs[(a+1)%3]+r[1]]-=1
   if z==e:ans.append((u0+u1+u2,[r0,r1,r2],[u0,u1,u2]))
  return min(ans)
 G0=[([-1,-2,1],[(32,[-1,1,0,-1,1,-1,1,0],Q(1,3)),(32,[0,0,0,1,-1,1,-1,0],Q(1,3)),
                 (32,[1,-1,0,-1,1,1,-1,0],Q(1,6)),(32,[1,-1,0,1,-1,-1,1,0],Q(1,6))]),
     ([-1,2,1],[(32,[0,-1,1,-1,1,1,0,-1],Q(1,6)),(32,[0,-1,1,1,-1,-1,0,1],Q(1,6)),
                (32,[0,0,0,-1,1,-1,0,1],Q(1,3)),(32,[0,1,-1,1,-1,1,0,-1],Q(1,3))]),
     ([1,0,1],[(0,[-1,1,0,1,-1,-1,1,0],Q(1,2)),(32,[1,-1,0,-1,1,1,-1,0],Q(1,2))])]
 out=[]
 for coeff,L in G0:
  g=fmpq_poly(coeff);assert sum(w for i,e,w in L)==1
  assert [sum(w*e[a]for i,e,w in L)for a in range(sum(Dims))]==[0]*sum(Dims)
  V=[vals(g,i,e)for i,e,w in L]
  mu=sum(w*v[0]for (i,e,w),v in zip(L,V));assert mu<0
  out.append(dict(pole=coeff,average_atom_order=str(mu),
                   witness=[(i,e,str(w),v)for (i,e,w),v in zip(L,V)]))
 doc=dict(arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),pole_scout_sha=hashlib.sha256(U.read_bytes()).hexdigest(),
   even_symmetries=len(S),full_complex_commutant_dims=Dims,symmetry_factor_entry_checks=count,
   exact_balanced_pole_obstructions=out)
 st=json.dumps(doc,indent=2)+'\n';Path('replay-D932-DPS48-core-arc-no-pole-regularization.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),doc)
if __name__=='__main__':main()
