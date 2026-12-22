#!/usr/bin/env python3
"""Multi-marker checkerboards; rank comparison of exact families with more active rows."""
from pathlib import Path
from itertools import product
import numpy as np,json,hashlib
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
from verify_D1083_Strassen_square_marked_mixed_components import gm,q,P,I
from verify_D1094_Strassen_square_checkerboard_components import stab

def pair_proj(X,R,t):
 s,v=t
 A=[a for a in range(3)if np.array_equal(R[s,a]+R[v,a],I)]
 assert len(A)==1
 a=A[0];return a,R[s,a]
def stab2(X,R,t,rng):
 a,J=pair_proj(X,R,t)
 D=I-J
 h=int(rng.choice([1,-1,2,-2,3,4,5,7]))
 U=q(J+h*D);V=q(J+pow(h%P,-1,P)*D)
 Z=q(X.copy());Z[:,a]=q(U@Z[:,a]);Z[:,(a-1)%3]=q(Z[:,(a-1)%3]@V)
 for j in t:
  w=1
  for b in range(3):
   k=next(k for k in range(4)if X[j,b].ravel()[k]%P)
   v=int(Z[j,b].ravel()[k])*pow(int(X[j,b].ravel()[k])%P,-1,P)%P
   assert v and np.array_equal(Z[j,b],q(v*X[j,b]))
   w=w*v%P
  assert w==1
  Z[j]=q(X[j])
 return Z,h

def sample(X,R,A0,A1,C,seed):
 c={C[0]:A0,C[1]:A1}
 r=dict([(i,(C[1],))for i in A0]+[(i,(C[0],))for i in A1])
 rng=np.random.default_rng(seed)
 U=np.repeat(X[None],7,axis=0)%P;V=U.copy();G=[]
 for i,t in sorted(r.items()):
  V[i],H=stab(X,R,t[0],rng);G.append(('inner',i,t,H))
 for j,t in sorted(c.items()):
  U[j],H=(stab(X,R,t[0],rng)if len(t)==1 else stab2(X,R,t,rng));G.append(('outer',j,t,H))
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
  for k,T in sorted(data.items()):
   def insert(D):
    G=np.zeros_like(Q)
    for l,a in product(range(7),range(3)):
      if axis==0:G[7*k+l,a]=np.kron(Other[l,k,a],D[l,a])
      else:G[7*l+k,a]=np.kron(D[l,a],Other[l,k,a])
    L.append(G.ravel())
   if len(T)==1 and T[0]==0:
    for f in range(4):
     E=np.eye(4,dtype=np.int64)[f].reshape(2,2)
     insert(E@Y[k]-Y[k]@E)
    continue
   if len(T)==1:M0=[(a,I-R[T[0],a])for a in range(3)]
   else:
    a,J=pair_proj(X,R,T);M0=[(a,I-J)]
   for a,E in M0:
    D=np.zeros_like(X)
    D[:,a]=E@Y[k,:,a];D[:,(a-1)%3]=-Y[k,:,(a-1)%3]@E
    D[list(T)]=0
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
 for g0,g1 in [((1,3),(0,)),((1,3),(2,5))]:
  num=143+len(g0)+len(g1)+9 if len(g1)==1 else 143+3*(len(g0)+len(g1))+2
  if len(g1)==1:num=143+3*(len(g0)+len(g1))+4
  for C in [(0,1),(1,3),(1,2)]:
   for t in range(4):
    seed=109751+len(g1)*100+C[0]*10+C[1]+t
    Q,U,V,G,rows,cols,r,c=sample(X,R,g0,g1,C,seed)
    if not all(max(v)>4 for v in rows+cols):continue
    assert np.array_equal(E,q(np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2))))
    J=make(Q)
    L=tangent(X,R,Q,U,V,r,c)
    if not D:assert not np.any(q(L@J))
    g,j=gm(L),gm(J)
    v=dict(r=r,c=c,seed=seed,conditional_gauges=G,rows=rows,cols=cols,family_differential=g,full_jacobian=j)
    D.append(v);print(v,flush=True)
    F=Path('scout-D1097-Strassen-square-larger-checkerboard.json')
    b=json.dumps(D,separators=(',',':'))+'\n';F.write_text(b);print(hashlib.sha256(b.encode()).hexdigest(),flush=True)
    if (g,j)==(num,2352-num):break
   else:print('NO MATCH',g0,g1,C,flush=True)
if __name__=='__main__':main()
