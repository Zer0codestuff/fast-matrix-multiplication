#!/usr/bin/env python3
"""Find smooth 170-dim mixed components at the seven distinguished inner atom fibers."""
from pathlib import Path
from itertools import product
import numpy as np,json,hashlib
from verify_D873_DPS48_full_tangent import mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
from verify_D1080_Strassen_square_two_components import mdet
from scout_D1082_Strassen_square_mixed_disjoint_component import M

P=1009
q=lambda A:A%P
I=np.eye(2,dtype=np.int64)
def gm(A):return mod(q(A),P).rank()
def sample(X,s,seed):
 rng=np.random.default_rng(seed)
 T=[];U=[]
 for a in range(3):
  u,v=rng.integers(-2,3,2);T.append((int(u),int(v)))
 O=X.copy()
 for a,(u,v)in enumerate(T):
  F,G=M(u,v);O[:,a]=q(F@O[:,a]);O[:,(a-1)%3]=q(O[:,(a-1)%3]@G)
 Y=np.repeat(X[None],7,axis=0)%P
 Proj=None
 if s==0:
  for i in range(7):
   u,v=rng.integers(-2,3,2);U.append((int(u),int(v)));F,G=M(u,v)
   Y[i]=q(F@Y[i]@G)
 else:
  Proj=np.stack([q(X[s,a]@X[s,(a+1)%3]@X[s,(a+2)%3])for a in range(3)])
  assert np.array_equal(q(Proj@Proj),Proj)
  for a in range(3):
   assert gm(Proj[a])==1
   assert np.array_equal(q(Proj[a]@X[s,a]),q(X[s,a]))
   assert np.array_equal(q(X[s,(a-1)%3]@Proj[a]),q(X[s,(a-1)%3]))
  for i in range(7):
   for a in range(3):
    h=int(rng.choice([1,-1,2,-2,3,4,5,7]));U.append(h)
    A=q(Proj[a]+h*(I-Proj[a]));B=q(Proj[a]+pow(h%P,-1,P)*(I-Proj[a]))
    assert np.array_equal(q(A@B),I)
    Y[i,:,a]=q(A@Y[i,:,a]);Y[i,:,(a-1)%3]=q(Y[i,:,(a-1)%3]@B)
 assert np.array_equal(Y[:,s],np.repeat(q(X[s])[None],7,axis=0))
 Q=np.array([[q(np.kron(O[i,a]if j==s else X[i,a],Y[i,j,a]))for a in range(3)]for i,j in product(range(7),repeat=2)])
 K=Q.reshape(7,7,3,16)
 cols=[[gm(K[:,j,a])for a in range(3)]for j in range(7)]
 rows=[[gm(K[i,:,a])for a in range(3)]for i in range(7)]
 return Q,O,Y,Proj,T,U,cols,rows

def tangent(X,s,Q,O,Y,Proj):
 L=[]
 for h,k in product(range(49),range(2)):
  G=np.zeros_like(Q);G[h,k]=Q[h,k];G[h,2]=-Q[h,2];L.append(G.ravel())
 for i in range(7):
  if s==0:
   for q0 in range(4):
    F=np.eye(4,dtype=np.int64)[q0].reshape(2,2)
    G=np.zeros_like(Q)
    for j,a in product(range(7),range(3)):
     G[7*i+j,a]=np.kron(X[i,a],F@Y[i,j,a]-Y[i,j,a]@F)
    L.append(G.ravel())
  else:
   for a in range(3):
    F=I-Proj[a]
    G=np.zeros_like(Q)
    for j in range(7):
     G[7*i+j,a]=np.kron(X[i,a],F@Y[i,j,a])
     G[7*i+j,(a-1)%3]=np.kron(X[i,(a-1)%3],-Y[i,j,(a-1)%3]@F)
    assert not np.any(q(G[7*i+s]))
    L.append(G.ravel())
 for a,z in product(range(3),range(4)):
  F=np.eye(4,dtype=np.int64)[z].reshape(2,2)
  G=np.zeros_like(Q)
  for i in range(7):
   G[7*i+s,a]=np.kron(F@O[i,a],X[s,a])
   G[7*i+s,(a-1)%3]=np.kron(-O[i,(a-1)%3]@F,X[s,(a-1)%3])
  L.append(G.ravel())
 for a,z in product(range(3),range(16)):
  F=np.eye(16,dtype=np.int64)[z].reshape(4,4)
  G=np.zeros_like(Q);G[:,a]=F@Q[:,a];G[:,(a-1)%3]=-Q[:,(a-1)%3]@F
  L.append(G.ravel())
 return q(np.stack(L))
def main():
 E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=1
 X,_=standard();X=X.reshape(7,3,2,2)
 O=[]
 for s in range(7):
  outs=[]
  for t in range(10):
   seed=108353+s*100+t
   Q,A,B,H,R,S,cols,rows=sample(X,s,seed)
   distinct=all(max(z)>4 for k,z in enumerate(cols)if k!=s)and all(max(z)>4 for z in rows)
   if not distinct:continue
   assert np.array_equal(E,q(np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2))))
   J=make(Q)
   r=gm(J)
   G=tangent(X,s,Q,A,B,H)
   assert not np.any(q(G@J))
   g=gm(G)
   print(s,t,g,r,cols,rows,flush=True)
   outs.append((t,g,r,cols,rows))
   if (g,r)!=(170,2182):continue
   O.append(dict(marker=s,seed=seed,outer_gauges=R,conditional_gauges=S,columns=cols,rows=rows,
           family_minor=mdet(G,P),full_minor=mdet(J,P)))
   f=Path('verify-D1083-Strassen-square-marked-mixed-components.json')
   z=json.dumps(O,separators=(',',':'))+'\n';f.write_text(z);print('PASS',s,hashlib.sha256(z.encode()).hexdigest(),flush=True)
   break
  else:print('NO',s,outs,flush=True)
if __name__=='__main__':main()
