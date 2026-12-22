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
 L=fmpq_mat(len(Sub),len(Sub),Sub.reshape(-1).tolist()).inv()
 unf=[S[i]for i in fixed]
 def solve(rhs,den):
  z=fmpq_mat(len(Sub),1,[int(v)for v in rhs[rows]])
  Y=L*z
  v=[Q(str(q))for q in Y.entries()];r=lcm(*(q.denominator for q in v))
  Z=np.array([int(r*q)for q in v],object)
  q=G.astype(object)@Z-np.array(rhs,dtype=object)*r
  if np.any(q):
   bad=int(np.flatnonzero(q)[0]);print('obstruction',bad,int(q[bad]),flush=True)
   return None,dict(equation=bad,nonzero_primitive_residue=str(q[bad]),forcing_denominator=den,
                         exact_rhs_weights=[(i,str(q))for i,q in zip(rows,(fmpq_mat(1,len(Sub),G[bad].tolist())*L).entries())if q])
  V=np.zeros(len(W),object);V[unf]=Z
  return (V,r*den),None
 x,fail=solve(-C[:,t0],1);assert fail is None
 V,d=x;V[S[t0]]=d
 X=V@W.astype(object);q=gcd(*X.tolist());X//=q
 assert not np.any(X@J.astype(object))
 S0=[(T0.astype(object).reshape(-1),1),(X,1)]
 parameter_scale=Q(d,q);print('starting with parameter derivative',parameter_scale,'largest coeff',np.max(abs(X)),flush=True)
 def F1(A,B):
  I,sg,f=Dim[2]
  C=A[:32].reshape(96,16)[:,I[:,0]]*B[:32].reshape(96,16)[:,I[:,1]]*sg
  return np.sum(C.reshape(96,36,f),axis=2).reshape(-1)
 def F2(A,B,C):
  I,sg,f=Dim[3]
  D=A[32:].reshape(48,16)[:,I[:,0]]*B[32:].reshape(48,16)[:,I[:,1]]*C[32:].reshape(48,16)[:,I[:,2]]*sg
  return np.sum(D.reshape(48,16,f),axis=2).reshape(-1)
 bad=None
 for n in range(2,14):
  K=[(i,j,n-i-j)for i in range(n)for j in range(n-i+1) if n-i-j<n and j<n]
  de=lcm(*(S0[i][1]*S0[j][1]*S0[k][1]for i,j,k in K),*(S0[i][1]*S0[n-i][1]for i in range(1,n)))
  mx=max(int(np.max(abs(v)))for v,d in S0);bd=mx**3*max(de//(S0[i][1]*S0[j][1]*S0[k][1])for i,j,k in K)*len(K)*48
  ty=np.int64 if bd<2**62 else object
  A0=[V.reshape(48,3,16).astype(ty)for V,d in S0]
  F=np.zeros(4096,ty);B=np.zeros(3456,ty);C2=np.zeros(768,ty)
  for i in range(1,n):
   j=n-i;B-=(de//(S0[i][1]*S0[j][1]))*F1(A0[i],A0[j])
  for i,j,k in K:
   a,b,c=A0[i],A0[j],A0[k];t=de//(S0[i][1]*S0[j][1]*S0[k][1])
   if ty is object:
    y=sum(a[i0,0,:,None,None]*b[i0,1,None,:,None]*c[i0,2,None,None,:]for i0 in range(48)).reshape(-1)
   else:y=np.einsum('ti,tj,tk->ijk',a[:,0],b[:,1],c[:,2]).reshape(-1)
   F-=t*y
   C2-=t*F2(a,b,c)
  RHS=np.r_[F,B,C2];V,bad=solve(RHS,de)
  if bad is not None:break
  A,d=V;y=A@W.astype(object);q=gcd(d,*y.tolist())
  S0.append((y//q,d//q));print(n,'nnz',np.count_nonzero(y),'denom',d//q,'width',int(np.max(np.abs(y//q))).bit_length(),flush=True)
 doc=dict(slice_pin=hashlib.sha256(P.read_bytes()).hexdigest(),selected_free_coordinate=S[t0],param_derivative=str(parameter_scale),
     order=len(S0)-1,obstruction=bad,
     jets=[[k,d,[(j,int(v))for j,v in enumerate(x)if v]]for k,(x,d) in enumerate(S0)])
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D916-DPS48-third-character-jets.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),doc['order'],bad and bad['equation'])
if __name__=='__main__':main()
