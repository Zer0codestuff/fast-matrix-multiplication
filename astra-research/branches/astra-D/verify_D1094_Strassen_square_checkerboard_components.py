#!/usr/bin/env python3
"""Checkerboard conditional-gauge families outside all previously marked components."""
import json,hashlib
from pathlib import Path
from itertools import product,combinations
import numpy as np
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
from verify_D1083_Strassen_square_marked_mixed_components import gm,q,P,I
from scout_D1082_Strassen_square_mixed_disjoint_component import M

def stab(X,R,t,rng):
 if t==0:
  u,v=map(int,rng.integers(-2,3,2));A,B=M(u,v);A=q(A);B=q(B)
  Y=q(A@X@B)
  assert np.array_equal(Y[t],q(X[t]))
  return Y,(u,v)
 Y=q(X.copy());H=[];Proj=R[t]
 for a in range(3):
  h=int(rng.choice([1,-1,2,-2,3,4,5,7]));H.append(h)
  A=q(Proj[a]+h*(I-Proj[a]));B=q(Proj[a]+pow(h%P,-1,P)*(I-Proj[a]))
  Y[:,a]=q(A@Y[:,a]);Y[:,(a-1)%3]=q(Y[:,(a-1)%3]@B)
 assert np.array_equal(Y[t],q(X[t]))
 return Y,H
def sample(X,R,r0,c0,seed,swap):
 r=dict(zip(r0,c0 if not swap else c0[::-1]))
 c={k:next(i for i in r0 if r[i]!=k)for k in c0}
 rng=np.random.default_rng(seed)
 U=np.repeat(X[None],7,axis=0)%P;V=U.copy()
 G=[]
 for i,t in sorted(r.items()):
  V[i],H=stab(X,R,t,rng);G.append(('inner',i,t,H))
 for j,t in sorted(c.items()):
  U[j],H=stab(X,R,t,rng);G.append(('outer',j,t,H))
 Q=np.array([[q(np.kron(U[j,i,a],V[i,j,a]))for a in range(3)]for i,j in product(range(7),repeat=2)])
 K=Q.reshape(7,7,3,16)
 cols=[[gm(K[:,j,a])for a in range(3)]for j in range(7)]
 rows=[[gm(K[i,:,a])for a in range(3)]for i in range(7)]
 return Q,U,V,G,rows,cols,r,c

def tangent(X,R,Q,U,V,r,c):
 L=[]
 for h,k in product(range(49),range(2)):
  G=np.zeros_like(Q);G[h,k]=Q[h,k];G[h,2]=-Q[h,2];L.append(G.ravel())
 for axis,data,Y,Other in ((0,r,V,U),(1,c,U,V)):
  for k,t in sorted(data.items()):
   def insert(D):
    G=np.zeros_like(Q)
    for l,a in product(range(7),range(3)):
      if axis==0:G[7*k+l,a]=np.kron(Other[l,k,a],D[l,a])
      else:G[7*l+k,a]=np.kron(D[l,a],Other[l,k,a])
    L.append(G.ravel())
   if t==0:
    for f in range(4):
     E=np.eye(4,dtype=np.int64)[f].reshape(2,2)
     insert(E@Y[k]-Y[k]@E)
   else:
    for a in range(3):
     E=I-R[t,a];D=np.zeros_like(X)
     D[:,a]=E@Y[k,:,a];D[:,(a-1)%3]=-Y[k,:,(a-1)%3]@E
     insert(D)
 for a,z in product(range(3),range(16)):
  F=np.eye(16,dtype=np.int64)[z].reshape(4,4)
  G=np.zeros_like(Q);G[:,a]=F@Q[:,a];G[:,(a-1)%3]=-Q[:,(a-1)%3]@F
  L.append(G.ravel())
 return q(np.stack(L))

def main():
 E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=1
 X,_=standard();X=X.reshape(7,3,2,2)
 R=np.stack([X[:,a]@X[:,(a+1)%3]@X[:,(a+2)%3]for a in range(3)],axis=1)
 D=[]
 for r0,c0 in [((0,1),(0,1)),((0,1),(1,3)),((1,3),(1,3)),((1,2),(4,5))]:
  for s in (False,True):
   for t in range(10):
    seed=109441+100*r0[0]+100*c0[0]+20*int(s)+t
    Q,U,V,G,rows,cols,r,c=sample(X,R,r0,c0,seed,s)
    if not all(max(v)>4 for v in rows+cols):continue
    assert np.array_equal(E,q(np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2))))
    J=make(Q)
    L=tangent(X,R,Q,U,V,r,c)
    if not D:assert not np.any(q(L@J))
    g,j=gm(L),gm(J)
    v=dict(r=r,c=c,seed=seed,conditional_gauges=G,rows=rows,cols=cols,family_differential=g,full_jacobian=j)
    D.append(v);print(v,flush=True)
    F=Path('verify-D1094-Strassen-square-checkerboard-components.json')
    b=json.dumps(D,separators=(',',':'))+'\n';F.write_text(b);print(hashlib.sha256(b.encode()).hexdigest(),flush=True)
    if (g,j)==(155,2197):break
   else:print('NO MATCH',r0,c0,s,flush=True)
if __name__=='__main__':main()
