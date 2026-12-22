#!/usr/bin/env python3
"""Exact 1-D jets in the + kernel of the third profile character."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from math import gcd,lcm
from flint import fmpq_mat,nmod_mat
import numpy as np,hashlib,json
from verify_D873_DPS48_full_tangent import raw,mod,gauge
p=1009
def main():
 P=Path('scout-D915-DPS48-third-character-slice.json');z=json.loads(P.read_bytes())
 T0,ds,J0=raw();W=np.zeros((z['variables'],2304),np.int64)
 for j,L in enumerate(z['full_ambient_tangent_basis']):
  for i,q in L:W[j,i]=q
 Jc=[];Dim={}
 for m in (2,3):
  I=[];sg=[]
  for s in combinations(range(4),m):
   for t in combinations(range(4),m):
    for j in permutations(range(m)):
     I.append([4*s[k]+t[j[k]]for k in range(m)])
     sg.append((-1)**sum(j[a]>j[b]for a,b in combinations(range(m),2)))
  Dim[m]=(np.array(I),np.array(sg),len(P0:=list(permutations(range(m)))))
 for i,a in product(range(48),range(3)):
  m=2+(i>=32);M=T0[i,a].reshape(4,4)
  for s in combinations(range(4),m):
   for t in combinations(range(4),m):
    X=M[np.ix_(s,t)];Z=np.zeros(2304,np.int64).reshape(48,3,4,4)
    for k,l in product(range(m),repeat=2):
     Y=np.delete(np.delete(X,k,0),l,1)
     Z[i,a,s[k],t[l]]=(-1)**(k+l)*(int(Y[0,0])if m==2 else int(Y[0,0]*Y[1,1]-Y[0,1]*Y[1,0]))
    Jc.append(Z.reshape(-1))
 J=np.column_stack([J0.astype(np.int64),np.array(Jc).T])
 K=gauge(T0);G=np.vstack((W,K))
 M,r=mod(G.T%p,p).nullspace()
 R=np.array(list(map(int,M.entries())),np.int64).reshape(len(G),len(G))[:len(W),:r].T
 A,n=mod(R%p,p).rref();assert n==7
 gp=[next(j for j in range(len(W))if A[i,j])for i in range(n)]
 S=[j for j in range(len(W))if j not in set(gp)]
 C=J.T@W[S].T;s,n=mod(C%p,p).rref();assert n==68
 fixed=[next(j for j in range(len(S))if s[i,j])for i in range(n)]
 t0=next(j for j in range(len(S))if j not in set(fixed))
 G=C[:,fixed];A,r=mod(G.T%p,p).rref();assert r==68
 rows=[next(j for j in range(G.shape[0])if A[i,j])for i in range(r)]
 Sub=G[rows]
 L=mod(Sub%p,p).inv()
 unf=[S[i]for i in fixed]
 Jpin=Path('verify-D916-DPS48-third-character-jets.json')
 jj=json.loads(Jpin.read_bytes())
 S0=[]
 for n,d,R in jj['jets']:
  X=np.zeros(2304,np.int64);C=pow(d,-1,p)
  for i,q in R:X[i]=q*C%p
  S0.append(X.reshape(48,3,16))
 def F1(A,B):
  I,sg,f=Dim[2]
  C=A[:32].reshape(96,16)[:,I[:,0]]*B[:32].reshape(96,16)[:,I[:,1]]*sg
  return np.sum(C.reshape(96,36,f),axis=2).reshape(-1)
 def F2(A,B,C):
  I,sg,f=Dim[3]
  D=A[32:].reshape(48,16)[:,I[:,0]]*B[32:].reshape(48,16)[:,I[:,1]]*C[32:].reshape(48,16)[:,I[:,2]]*sg
  return np.sum(D.reshape(48,16,f),axis=2).reshape(-1)
 bad=None
 for n in range(len(S0),38):
  F=np.zeros(4096,np.int64);B=np.zeros(3456,np.int64);C2=np.zeros(768,np.int64)
  for i in range(1,n):B-=F1(S0[i],S0[n-i])
  for i in range(n):
   for j in range(n-i+1):
    k=n-i-j
    if max(i,j,k)>=n:continue
    a,b,c=S0[i],S0[j],S0[k]
    F-=np.einsum('ti,tj,tk->ijk',a[:,0],b[:,1],c[:,2]).reshape(-1)
    C2-=F2(a,b,c)
  RHS=np.r_[F,B,C2]%p
  Z=L*mod(RHS[rows,None],p)
  q=np.array(list(map(int,Z.entries())),np.int64)
  bad0=(G@q-RHS)%p
  if np.any(bad0):
   k=int(np.flatnonzero(bad0)[0]);bad=[n,k,int(bad0[k])];break
  R=q@W[unf]%p;S0.append(R.reshape(48,3,16))
  if n%4==0:print(n,flush=True)
 doc=dict(modular_profile=p,exact_anchor_jet_sha=hashlib.sha256(Jpin.read_bytes()).hexdigest(),
     order=len(S0)-1,first_possible_bad=bad,jets=[Q.reshape(-1).tolist()for Q in S0])
 st=json.dumps(doc,separators=(',',':'))+'\n';Path('scout-D920-DPS48-third-character-long-modular-jets.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),len(S0)-1,bad,flush=True)
if __name__=='__main__':main()
