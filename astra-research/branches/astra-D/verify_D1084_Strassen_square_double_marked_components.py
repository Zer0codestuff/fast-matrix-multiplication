#!/usr/bin/env python3
"""Nine unordered rank-one marker pairs each with a common projective gauge axis."""
from pathlib import Path
from itertools import product,combinations
import numpy as np,json,hashlib
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
from verify_D1083_Strassen_square_marked_mixed_components import gm,q,P,I
from scout_D1082_Strassen_square_mixed_disjoint_component import M

def samples(X,S,Proj,a0,seed):
 rng=np.random.default_rng(seed)
 T={};Os={}
 for j in S:
  T[j]=[list(map(int,rng.integers(-2,3,2)))for a in range(3)]
  O=X.copy()
  for a,(u,v)in enumerate(T[j]):
   F,G=M(u,v);O[:,a]=q(F@O[:,a]);O[:,(a-1)%3]=q(O[:,(a-1)%3]@G)
  Os[j]=q(O)
 D=I-Proj
 V=[]
 Y=np.repeat(X[None],7,axis=0)%P
 for i in range(7):
  h=int(rng.choice([1,-1,2,-2,3,4,5,7]));V.append(h)
  A=q(Proj+h*D);B=q(Proj+pow(h%P,-1,P)*D)
  assert np.array_equal(q(A@B),I)
  Y[i,:,a0]=q(A@Y[i,:,a0]);Y[i,:,(a0-1)%3]=q(Y[i,:,(a0-1)%3]@B)
  for j in S:
   d=1
   for a in range(3):
    R=X[j,a].ravel();k=next(k for k in range(4)if R[k]%P)
    z=int(Y[i,j,a].ravel()[k])*pow(int(R[k])%P,-1,P)%P
    assert z and np.array_equal(q(z*X[j,a]),Y[i,j,a])
    d=d*z%P
   assert d==1
   Y[i,j]=q(X[j])
 Q=np.array([[q(np.kron((Os[j]if j in S else X)[i,a],Y[i,j,a]))for a in range(3)]for i,j in product(range(7),repeat=2)])
 K=Q.reshape(7,7,3,16)
 cols=[[gm(K[:,j,a])for a in range(3)]for j in range(7)]
 rows=[[gm(K[i,:,a])for a in range(3)]for i in range(7)]
 return Q,Y,Os,T,V,cols,rows

def tangent(X,S,Proj,a0,Q,Y,Os):
 L=[]
 for h,k in product(range(49),range(2)):
  G=np.zeros_like(Q);G[h,k]=Q[h,k];G[h,2]=-Q[h,2];L.append(G.ravel())
 D=I-Proj
 for i in range(7):
  G=np.zeros_like(Q)
  for j in range(7):
   if j in S:continue
   G[7*i+j,a0]=np.kron(X[i,a0],D@Y[i,j,a0])
   G[7*i+j,(a0-1)%3]=np.kron(X[i,(a0-1)%3],-Y[i,j,(a0-1)%3]@D)
  L.append(G.ravel())
 for j,a,z in product(S,range(3),range(4)):
  F=np.eye(4,dtype=np.int64)[z].reshape(2,2)
  G=np.zeros_like(Q)
  O=Os[j]
  for i in range(7):
   G[7*i+j,a]=np.kron(F@O[i,a],X[j,a])
   G[7*i+j,(a-1)%3]=np.kron(-O[i,(a-1)%3]@F,X[j,(a-1)%3])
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
 R=np.stack([X[:,a]@X[:,(a+1)%3]@X[:,(a+2)%3]for a in range(3)],axis=1)
 O=[];num=0
 for s,t in combinations(range(1,7),2):
  T=[a for a in range(3)if np.array_equal(R[s,a]@R[t,a],R[t,a]@R[s,a])]
  if not T:continue
  assert len(T)==1
  num+=1
  a=T[0];Y=R[s,a];assert np.array_equal(R[t,a]+Y,I)
  for trial in range(10):
   seed=108441+1000*s+100*t+trial
   Q,V,U,g,h,cols,rows=samples(X,(s,t),Y,a,seed)
   distinct=all(max(z)>4 for k,z in enumerate(cols)if k not in (s,t))and all(max(z)>4 for z in rows)
   if not distinct:continue
   assert np.array_equal(E,q(np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2))))
   J=make(Q)
   r=gm(J)
   G=tangent(X,(s,t),Y,a,Q,V,U);dim=gm(G)
   if not O:assert not np.any(q(G@J))
   print((s,t),a,trial,dim,r,cols,rows,flush=True)
   if (dim,r)!=(167,2185):continue
   O.append(dict(marker=[s,t],axis=a,seed=seed,outer_gauges=g,conditional_gauges=h,columns=cols,rows=rows,
                 family_rank=dim,full_jacobian_rank=r))
   f=Path('verify-D1084-Strassen-square-double-marked-components.json')
   z=json.dumps(O,separators=(',',':'))+'\n';f.write_text(z);print('PASS',s,t,hashlib.sha256(z.encode()).hexdigest(),flush=True)
   break
  else:print('NO',s,t,flush=True)
 assert num==9
if __name__=='__main__':main()
