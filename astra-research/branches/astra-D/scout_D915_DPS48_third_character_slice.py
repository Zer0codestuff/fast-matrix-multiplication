#!/usr/bin/env python3
"""Build a gauge-reduced exact symmetry slice for the third 1-D profile character."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import hashlib,json,numpy as np
from sympy import Matrix
from flint import fmpq_mat
from verify_D873_DPS48_full_tangent import raw,mod,gauge
p=1009
def main():
 P=Path('scout-D913-DPS48-profile-symmetry-tangent.json')
 J=Path('scout-D914-DPS48-profile-one-dimensional-characters.json')
 z=json.loads(P.read_bytes());j=json.loads(J.read_bytes())
 selected=[h for h,r in zip(z['orbit'],j['lines'][2]['flags'])if r==1]
 assert len(selected)==32
 T0,ds,J0=raw();T=[[Matrix(4,4,list(map(int,A)))for A in b]for b in T0]
 D=sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))
 def read(f):
  u=json.loads(Path(f).read_bytes());return [Matrix(4,4,v)for v in u['physical_gauges']],u['term_permutation'],[[Matrix([v])[0]for v in q]for q in u['atom_factor_ratios']]
 H,h,r0=read(D[0]);Sub=[];s=[1,0,2]
 for obj in selected:
  G,q,ts=read(obj['label']);o=obj['odd']
  QQ=[G[a]*H[(s[a]+1)%3].inv().T for a in range(3)] if not o else G
  IQ=[A.inv()for A in QQ]
  P0=[q[h[i]]for i in range(48)] if not o else q
  rho=[[r0[i][s[a]]*ts[h[i]][a]for a in range(3)]for i in range(48)] if not o else ts
  maps=[0,1,2] if not o else s
  Sub.append((P0,QQ,IQ,rho,maps,o))
 def act(g,i,b,M):
  q,A,B,r,s,o=g
  return A[b]*(M.T if o else M)*B[(b+1)%3]*ds[b]/(r[i][b]*ds[s[b]])
 Todo=set(product(range(48),range(3)));Orbit=[]
 while Todo:
  i,a=min(Todo);O=set((g[0][i],g[4][a])for g in Sub);assert (i,a)in O
  Orbit.append(sorted(O));Todo-=O
 print('orbits',[len(q)for q in Orbit],flush=True)
 V=[]
 for O in Orbit:
  i,a=O[0];L=[]
  for g in Sub:
   P0,A,B,r,s,o=g
   if P0[i]!=i or s[a]!=a:continue
   C=[]
   for k in range(16):
    M=Matrix(4,4,[int(k==j)for j in range(16)])
    C.append(Matrix(list(act(g,i,a,M)-M)))
   L.append(Matrix.hstack(*C))
  K=Matrix.vstack(*L).nullspace()
  for L in K:
   V0=[Q(0)]*2304
   for j,b in O:
    g=next(g for g in Sub if g[0][i]==j and g[4][a]==b)
    C=act(g,i,b,Matrix(4,4,list(L)))
    for k,v in enumerate(C):
     V0[48*j+16*b+k]=Q(str(v))
   V.append(V0)
  print(O[0],len(O),len(K),flush=True)
 V=np.array(V,dtype=object);assert len(V)<300
 Jc=[];minor_keys=[]
 for i,a in product(range(48),range(3)):
  m=2+(i>=32);M=T0[i,a].reshape(4,4)
  for s in combinations(range(4),m):
   for t in combinations(range(4),m):
    X=M[np.ix_(s,t)];Z=np.zeros(2304,np.int64).reshape(48,3,4,4)
    for k,l in product(range(m),repeat=2):
     Y=np.delete(np.delete(X,k,0),l,1)
     Z[i,a,s[k],t[l]]=(-1)**(k+l)*(int(Y[0,0])if m==2 else int(Y[0,0]*Y[1,1]-Y[0,1]*Y[1,0]))
    Jc.append(Z.reshape(-1));minor_keys.append((i,a,s,t))
 A=np.column_stack([J0.astype(np.int64),np.array(Jc).T])
 from math import lcm
 fact=lcm(*(x.denominator for x in V.flat))
 W=np.array(V*fact,np.int64)
 assert np.all(W.astype(object)==V*fact)
 R=W@A;Z,n=mod(R%p,p).rref()
 G=gauge(T0);m=mod(G%p,p).rank();ng=mod(np.vstack([G,W])%p,p).rank()
 dim=len(W)-(ng-m)
 print('fixed vars',len(W),'rank',n,'gauge',dim,'nongauge',len(W)-n-dim,flush=True)
 doc=dict(tangent_group_sha=hashlib.sha256(P.read_bytes()).hexdigest(),character_sha=hashlib.sha256(J.read_bytes()).hexdigest(),
     orbits=Orbit,variables=len(W),leading_rank_mod1009=n,gauge_intersection_mod1009=dim,
     model_integer_scale=fact,full_ambient_tangent_basis=[[list([j,int(v)])for j,v in enumerate(R)if v]for R in W])
 st=json.dumps(doc,indent=2)+'\n';Path('scout-D915-DPS48-third-character-slice.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
