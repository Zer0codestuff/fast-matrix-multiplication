#!/usr/bin/env python3
"""Numerical convex physical-orbit stability scout for the rational core curve."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from fractions import Fraction as Q
import hashlib,json,numpy as np
from sympy import Matrix
from scipy.optimize import minimize
from verify_D873_DPS48_full_tangent import raw

def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json');z=json.loads(P.read_bytes())
 J=Path('scout-D899-DPS48-full-core-symmetry.json');w=json.loads(J.read_bytes())
 X=[];O=[];L=[];total=0
 for a in range(3):
  S=[Matrix(4,4,G['gauges'][a])for G in w['subgroup_matrices'] if not G['reflect']]
  M=[];B=[]
  for i,j in combinations_with_replacement(range(4),2):
   E=Matrix.zeros(4);E[i,j]=E[j,i]=1;B.append(E)
   M.append([x for k in S for x in k*E-E*k])
  W=Matrix(M).T.nullspace()
  C=[sum([d*b for d,b in zip(w,B)],Matrix.zeros(4))for w in W]
  K=sum([2**i*G for i,G in enumerate(C)],Matrix.zeros(4))
  E,Q0=np.linalg.eigh(np.array(K,dtype=float))
  Y=np.unique(np.round(E,10));idx=np.argmin(abs(E[:,None]-Y[None,:]),axis=1)
  assert len(Y)==len(C)
  R=np.zeros((4,len(Y)-1))
  for j,k in enumerate(idx):
   if k:R[j,k-1]=1
  X.append(R);O.append(Q0);L.append(len(Y)-1);total+=len(Y)-1
 XX=[]
 for a,x in enumerate(X):XX.append(np.pad(x,((0,0),(sum(L[:a]),sum(L[a+1:])))))
 M=[np.array([XX[a][i]-XX[(a+1)%3][j]for i,j in product(range(4),repeat=2)])for a in range(3)]
 Ppsi=np.array([XX[0][i]-XX[2][j]for i,j in product(range(4),repeat=2)])
 pp0=(M[0][:,None,None]+M[1][None,:,None]+M[2][None,None,:]).reshape(4096,5)
 pp1=(Ppsi[:,None]+M[2][None,:]).reshape(256,5)
 U,V=np.unique(np.vstack((pp0,pp1)),axis=0,return_inverse=True)
 T0,ds,_=raw();T0=T0.reshape(48,3,4,4)/np.array(ds).reshape(1,3,1,1)
 baseN=[]
 for i,h in enumerate(z['factors']):
  k,a=h['slot'],h['axis']
  D=np.array([float(Q(u))for u in h['denominator']])
  N=[np.array([float(Q(u))for u in w] or [0.]) for w in h['numerators']]
  baseN.append((k,a,D,N))
 def tape(t):
  T=T0.copy()
  for k,a,d,L0 in baseN:
   e=np.polynomial.polynomial.polyval(t,d)*ds[a]
   if abs(e)<1e-14:return None
   T[k,a].flat[:]=[np.polynomial.polynomial.polyval(t,w)/e for w in L0]
  for a in range(3):T[:,a]=O[a].T@T[:,a]@O[(a+1)%3]
  return T
 def coef(A,what):
  a,b,c=A.reshape(48,3,16).transpose(1,0,2)**2
  q=np.einsum('ti,tj,tk->ijk',a,b,c).reshape(-1)
  out=np.bincount(V[:4096],weights=q,minlength=len(U))
  if what==0:return out
  d=(A[:,0]@A[:,1]).reshape(48,16)**2
  p=np.einsum('ti,tj->ij',d,c).reshape(-1)
  return out+2*np.bincount(V[4096:],weights=p,minlength=len(U))
 pairs=[];s0=[]
 idx={tuple(k):i for i,k in enumerate(U)}
 for i,k in enumerate(U):
  if not np.any(k):s0.append(i);continue
  j=idx.get(tuple(-k),-1)
  if i<j:pairs.append((i,j))
 print('patterns',len(U),'opposes',len(pairs),'zeros',len(s0))
 minsc=[(1e9,None)for _ in range(2)]
 for t in (0,-1.00001,-.99999,0.99999,1.00001,2.,5.,-2.,-5.,0.25,0.5,0.75,0.01,0.02,0.03,0.04):
  A=tape(t)
  v=[]
  for a in range(2):
   C=coef(A,a)
   ss=sum(C[i]for i in s0)+2*sum(np.sqrt(C[i]*C[j])for i,j in pairs)
   v.append((ss,float(np.sum(C))))
  print(t,v)
if __name__=='__main__':main()
