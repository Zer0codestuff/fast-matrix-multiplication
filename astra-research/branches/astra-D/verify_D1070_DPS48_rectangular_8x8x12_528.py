#!/usr/bin/env python3
"""8×8×12 from the independent integral vertex tape: 48×(7+4) products."""
from itertools import product
from pathlib import Path
import numpy as np, json,hashlib
from sympy import Matrix
def pair(W):
 N=Matrix(W.tolist())
 assert abs(N.det())==1 and abs((N-Matrix.eye(W.shape[0])).det())==1
 return np.array(N.inv().tolist(),np.int64),np.array((N-Matrix.eye(W.shape[0])).inv().tolist(),np.int64)
def main():
 P=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json')
 D=json.loads(P.read_text())
 T=[np.array([[0,1],[1,1]],np.int64),np.array([[0,-1],[1,1]],np.int64),np.array([[0,0,1],[1,0,1],[0,1,0]],np.int64)]
 I=[np.eye(len(A),dtype=np.int64)for A in T];inv=list(map(pair,T))
 Z=[]
 for item in D['slot_factors']:
  L=[]
  for a,Y in enumerate(item):
   b=(a+1)%3
   F=np.zeros((4,4,len(T[a]),len(T[b]),len(T[a]),len(T[b])),np.int64) if a<2 else np.zeros((4,4,len(T[b]),len(T[a]),len(T[b]),len(T[a])),np.int64)
   def pm(j,k,d):
      return np.linalg.matrix_power(T[j],k) @ np.linalg.matrix_power(inv[j][0],d[2*j]) @ np.linalg.matrix_power(inv[j][1],d[2*j+1])
   for v,(e,c)in enumerate(Y):
    u,w=divmod(v,4)
    for k,z in c:
     assert k[(a+2)%3]==e[2*((a+2)%3)]==e[2*((a+2)%3)+1]==0
     f,g=pm(a,k[a],e),pm(b,k[b],e)
     if a<2:F[u,w]+=z*np.einsum('ir,sj->ijrs',f,g)
     else:F[w,u]+=z*np.einsum('ir,sj->ijrs',g,f)
   L.append(F)
  Z.append(L)
 # Standard square Strassen, placed on the first two C columns.
 X0=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64)
 Y0=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64)
 W0=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64)
 D0=[np.zeros((11,a,b),np.int64)for a,b in ((2,2),(2,3),(2,3))]
 for i,V in enumerate((X0,Y0,W0)):D0[i][:7,:,:2]=V.reshape(7,2,2)
 for t,(i,j)in enumerate(product(range(2),repeat=2),7):
   D0[0][t,i,j]=D0[1][t,j,2]=D0[2][t,i,2]=1
 A,B,C=D0
 K=np.einsum('tij,tkl,tpq->ijklpq',A,B,C);E=np.zeros_like(K)
 for i,j,k in product(range(2),range(2),range(3)):E[i,j,j,k,i,k]=1
 assert np.array_equal(K,E)
 F=[]
 for Ua,Vb,Wc in Z:
  A,B,C=D0
  U=np.einsum('tij,abijrs->tarbs',A,Ua).reshape(11,64)
  V=np.einsum('tij,abijrs->tarbs',B,Vb).reshape(11,96)
  W=np.einsum('trs,abijrs->taibj',C,Wc).reshape(11,96)
  F.append([U,V,W])
 U,V,W=[np.concatenate([x[a]for x in F])for a in range(3)]
 assert len(U)==528 and all(np.any(T,axis=1).all()for T in (U,V,W))
 bound=sum(int(a)*int(b)*int(c) for a,b,c in zip(*(np.abs(T).max(axis=1)for T in (U,V,W))))
 assert bound<2**62
 H=np.einsum('ti,tj,tk->ijk',U,V,W).reshape(8,8,8,12,8,12);E=np.zeros_like(H)
 for i,j,k in product(range(8),range(8),range(12)):E[i,j,j,k,i,k]=1
 assert np.array_equal(H,E),(np.count_nonzero(H-E),np.max(np.abs(H-E)))
 Y=dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),inner_variant='2x2x3 Strassen + 4',
    companions=[x.tolist()for x in T],output='ordinary row-major',rank_upper=528,all_brent_coefficients=int(H.size),
    all_exact=True,active_mod2=int(sum(np.any(U%2,axis=1)&np.any(V%2,axis=1)&np.any(W%2,axis=1))),
    max_abs_coefficient=max(int(np.abs(A).max())for A in (U,V,W)),term_factors=[list(map(list,z))for z in np.stack((U,V[:,:64],W[:,:64]),axis=1)] if False else [A.tolist()for A in (U,V,W)])
 path=Path('verify-D1070-DPS48-all-ring-8x8x12-rank528.json');s=json.dumps(Y,separators=(',',':'))+'\n';path.write_text(s)
 print(path,hashlib.sha256(s.encode()).hexdigest(),H.size,Y['active_mod2'],Y['max_abs_coefficient'])
if __name__=='__main__':main()
