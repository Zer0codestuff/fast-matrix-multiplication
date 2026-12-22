#!/usr/bin/env python3
"""Exploit exact +1 finite symmetry subgroup of the unique rank-two-core tangent."""
from pathlib import Path
from collections import Counter
import json,hashlib
from sympy import Matrix
from verify_D873_DPS48_full_tangent import raw

def main():
 P=Path('verify-D896-fixed-rank-two-core-jets.json')
 Z=json.loads(P.read_bytes());T0=raw()[0][32:].reshape(16,3,4,4)
 T=[[Matrix(4,4,list(map(int,A.reshape(-1))))for A in b] for b in T0]
 D=[0]*768
 for i,d,L in Z['jets']:
  if i==1:
   for j,u in L:D[j]=u
 X=[[Matrix(4,4,D[48*i+16*a:48*i+16*a+16])for a in range(3)]for i in range(16)]
 assert len(set(Z['slot_gauges'] if isinstance(Z['slot_gauges'],list) else range(Z['slot_gauges'])))==32
 def read(f):
  u=json.loads(f.read_bytes());return [Matrix(4,4,v)for v in u['physical_gauges']],u['term_permutation'],[[Matrix([v])[0]for v in q]for q in u['atom_factor_ratios']]
 U=sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))
 H,p,rs=read(U[0]);Sub=[];signs=Counter()
 for f in U:
  G,q,ts=read(f);s=[1,0,2]
  Q=[G[a]*H[(s[a]+1)%3].inv().T for a in range(3)]
  IQ=[A.inv()for A in Q]
  P0=[q[p[i]]-32 for i in range(32,48)]
  rho=[[rs[i][s[a]]*ts[p[i]][a]for a in range(3)]for i in range(32,48)]
  def act(i,a,M):return Q[a]*M*IQ[(a+1)%3]/rho[i][a]
  V=[None]*16
  for i,j in enumerate(P0):
   assert 0<=j<16
   assert rho[i][0]*rho[i][1]*rho[i][2]==1
   assert all(act(i,a,T[i][a])==T[j][a]for a in range(3))
   y=[act(i,a,X[i][a])for a in range(3)]
   coef=[y[a][next(k for k in range(16)if T[j][a][k])]/next(v for v in T[j][a]if v)for a in range(2)]
   V[j]=[y[0]-coef[0]*T[j][0],y[1]-coef[1]*T[j][1],y[2]+sum(coef)*T[j][2]]
  sign=+1 if V==X else -1
  assert all(V[i][a]==sign*X[i][a]for i in range(16)for a in range(3))
  signs[sign]+=1
  if sign>0:Sub.append((P0,Q,IQ,rho))
 print('signs',signs,flush=True)
 Todo=set(range(16));orbits=[]
 while Todo:
  i=min(Todo);O=set(h[0][i]for h in Sub);assert i in O;Todo-=O;orbits.append(sorted(O))
 print('orbits',orbits,flush=True)
 Z0=[]
 for O in orbits:
  j=O[0]
  for a in range(3):
   Anch=[]
   for P0,Q,IQ,rho in Sub:
    if P0[j]!=j:continue
    V=[]
    for i in range(16):
     E=Matrix(4,4,[int(k==i)for k in range(16)])
     V.append(Matrix(list(Q[a]*E*IQ[(a+1)%3]/rho[j][a]-E)))
    Anch.append(Matrix.hstack(*V))
   K=Matrix.vstack(*Anch).nullspace()
   for v in K:
    T1=[]
    for k in O:
     P0,Q,IQ,rho=next(L for L in Sub if L[0][j]==k)
     B=Q[a]*Matrix(4,4,list(v))*IQ[(a+1)%3]/rho[j][a]
     T1.append([k,[str(w)for w in B]])
    Z0.append(dict(orbit=O,axis=a,coordinates=T1))
   print(O,a,len(K),flush=True)
 doc=dict(jet_pin=hashlib.sha256(P.read_bytes()).hexdigest(),
     subgroup_matrices=[dict(permutation=q,gauges=[list(map(str,g))for g in G],scales=[list(map(str,r))for r in R])for q,G,_,R in Sub],
     orbits=orbits,fixed_linear_dimension=len(Z0),basis=Z0)
 st=json.dumps(doc,indent=2)+'\n';Path('scout-D898-DPS48-core-symmetry-reduction.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),len(Z0),flush=True)
if __name__=='__main__':main()
