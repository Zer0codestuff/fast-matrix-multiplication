#!/usr/bin/env python3
"""Exploit exact +1 finite symmetry subgroup of the unique rank-two-core tangent."""
from pathlib import Path
from collections import Counter
import json,hashlib
from sympy import Matrix
from verify_D873_DPS48_full_tangent import raw

def main():
 P=Path('verify-D896-fixed-rank-two-core-jets.json')
 Z=json.loads(P.read_bytes());T0,ds,_=raw();T0=T0[32:].reshape(16,3,4,4)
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
 def act(q,i,a,M):
  P0,Q,IQ,rho,maps,o=q;return Q[a]*(M.T if o else M)*IQ[(a+1)%3]*ds[a]/(rho[i][a]*ds[maps[a]])
 for f in U:
  G,q,ts=read(f);s=[1,0,2]
  for odd in (False,True):
   Q=[G[a]*H[(s[a]+1)%3].inv().T for a in range(3)] if not odd else G
   IQ=[A.inv()for A in Q]
   P0=[q[p[i]]-32 for i in range(32,48)] if not odd else [q[i]-32 for i in range(32,48)]
   rho=[[rs[i][s[a]]*ts[p[i]][a]for a in range(3)]for i in range(32,48)] if not odd else ts[32:]
   maps=[0,1,2] if not odd else s
   cand=(P0,Q,IQ,rho,maps,odd)
   V=[None]*16
   for i,j in enumerate(P0):
    assert 0<=j<16
    assert rho[i][0]*rho[i][1]*rho[i][2]==1
    assert all(act(cand,i,a,T[i][maps[a]])==T[j][a]for a in range(3))
    y=[act(cand,i,a,X[i][maps[a]])for a in range(3)]
    coef=[y[a][next(k for k in range(16)if T[j][a][k])]/next(v for v in T[j][a]if v)for a in range(2)]
    V[j]=[y[0]-coef[0]*T[j][0],y[1]-coef[1]*T[j][1],y[2]+sum(coef)*T[j][2]]
   sign=+1 if V==X else -1
   assert all(V[i][a]==sign*X[i][a]for i in range(16)for a in range(3))
   signs[odd,sign]+=1
   if sign>0:Sub.append(cand)
 print('signs',signs,flush=True)
 Todo=set((i,a)for i in range(16)for a in range(3));orbits=[]
 while Todo:
  i,a=min(Todo);O=set((h[0][i],h[4][a])for h in Sub);assert (i,a) in O;Todo-=O;orbits.append(sorted(O))
 print('orbits',[len(q)for q in orbits],flush=True)
 Z0=[]
 for O in orbits:
  j,a=O[0]
  Anch=[]
  for U0 in Sub:
   P0,Q,IQ,rho,maps,o=U0
   if P0[j]!=j or maps[a]!=a:continue
   V=[]
   for i in range(16):
    E=Matrix(4,4,[int(k==i)for k in range(16)])
    V.append(Matrix(list(act(U0,j,a,E)-E)))
   Anch.append(Matrix.hstack(*V))
  K=Matrix.vstack(*Anch).nullspace()
  for v in K:
   T1=[]
   for k,b in O:
    G0=next(L for L in Sub if L[0][j]==k and L[4][a]==b)
    B=act(G0,j,b,Matrix(4,4,list(v)))
    T1.append([k,b,[str(w)for w in B]])
   Z0.append(dict(orbit=O,coordinates=T1))
  print(len(O),O[0],len(K),flush=True)
 doc=dict(jet_pin=hashlib.sha256(P.read_bytes()).hexdigest(),
     subgroup_matrices=[dict(permutation=q,gauges=[list(map(str,g))for g in G],scales=[list(map(str,r))for r in R],axes=M,reflect=O)for q,G,_,R,M,O in Sub],
     orbits=orbits,fixed_linear_dimension=len(Z0),basis=Z0)
 st=json.dumps(doc,indent=2)+'\n';Path('scout-D899-DPS48-full-core-symmetry.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),len(Z0),flush=True)
if __name__=='__main__':main()
