#!/usr/bin/env python3
"""Verify the geometric 5-D angle/flag-preserving germ and rank modulo physical gauges."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations,permutations
from collections import Counter
import numpy as np
from sympy.polys.rings import ring
from sympy import QQ
from math import lcm
import json,hashlib
from verify_D873_DPS48_full_tangent import raw,mod,gauge
from replay_D881_surface_and_arithmetic import csum

def main():
 P=Path('verify-D887-DPS48-five-parameter-splice.json');z=json.loads(P.read_bytes())
 D=[{tuple(k):int(c) for k,c in K}for K in z['denominators']]
 p=1009;T,ds,_=raw();M=T.reshape(48,3,4,4)%p;dd=[pow(x,-1,p)for x in ds]
 B1=np.zeros((10,2304),np.int64);dd2=Path('verify-D873-DPS48-full-tangent.json')
 for j,L in enumerate(json.loads(dd2.read_bytes())['tangent_basis']):
  for i,v in L:B1[j,i]=v
 # Convert normalized integer ambient tangents to the source factors' units.
 H=(B1.reshape(10,48,3,4,4)*np.array(dd).reshape(1,1,3,1,1))%p
 kpin=Path('scout-D885-DPS48-profile-second-order.json')
 K=np.array(json.loads(kpin.read_bytes())['kernel'],np.int64)
 H=(K.T@H.reshape(10,2304)%p).reshape(7,48,3,4,4)
 GS=gauge(T);GSn=(GS.reshape(141+3,48,3,4,4)*np.array(dd).reshape(1,1,3,1,1)).reshape(144,2304)%p
 assert mod(GSn,p).rank()==141
 r=z['channels_per_slot'];starts=np.cumsum([0]+r)[:-1]
 def pal(M,col):
  if not col:M=M.T
  u=next(M[:,k]for k in range(4)if M[:,k].any())
  return tuple(u*pow(int(next(x for x in u if x)),-1,p)%p)
 R,x,y=ring("x,y",QQ)
 def det(W):
  m=len(W);v=R.zero
  for P in permutations(range(m)):
   a=R.one
   for i in range(m):a*=W[i][P[i]]
   v+=(-1)**sum(P[i]>P[j]for i in range(m)for j in range(i+1,m))*a
  return v
 def de_sparse(Z):
  F={}
  for k,L in Z:
   X=np.zeros(256,np.int64)
   for i,c in L:X[i]=c
   F[tuple(k)]=X.reshape(64,4)
  Y=[[R.zero]*4 for _ in range(64)]
  for (a,b),A in F.items():
   t=x**a*y**b
   for i,j in zip(*A.nonzero()):Y[i][j]+=int(A[i,j])*t
  return F,Y
 def matrix(H):
  u=np.reshape(H,(64,4))%p
  return [u[start:start+rr]for start,rr in zip(starts,r)]
 def diff(k,C,den):
  return C.get(k,np.zeros((64,4),np.int64))-C[0,0]*den.get(k,0)
 E=[];idx=[];fixed_ray_tests=0;plane_tests=0;GT=[]
 for a,A in enumerate(z['local_vertex_tapes']):
  b=(a-1)%3
  P,U=de_sparse(A['L_channels']);Q0,V=de_sparse(A['R_channels'])
  sc=pow(A['scale'],-1,p)
  for k in ([(1,0)] if a==1 else [(1,0),(0,1)]):
   X=np.zeros((48,3,4,4),np.int64)
   for i,z0 in enumerate(r):
    s=starts[i]
    X[i,a]=diff(k,P,D[a])[s:s+z0,:].T@Qfix(z,a,i,side=0,p=p)%p
    X[i,b]=Qfix(z,b,i,side=1,p=p)@diff(k,Q0,D[a])[s:s+z0,:]%p
   GT.append((X*sc)%p)
  for side,(cc,u) in enumerate(((a,U),(b,V))):
   col=side==0
   A0=np.array([ss*dd[cc]%p for ss in M[:,cc]],np.int64)
   HF=H[:,:,cc]
   if not col:
    A0=A0.transpose(0,2,1);HF=HF.transpose(0,1,3,2)
   G={}
   for i in range(32):
    v=pal(A0[i],True);G.setdefault(v,[]).append(i)
   assert [len(I)for I in G.values()]==[4]*8
   for g in G.values():
    for i,j in combinations(g,2):
     for h,l in combinations(range(4),2):
      assert not (u[starts[i]][h]*u[starts[j]][l]-u[starts[i]][l]*u[starts[j]][h]);fixed_ray_tests+=1
   for i in range(32,48):
    m0=A0[i];qm=HF[:,i]
    F0=mod(m0.T,p)
    N,nu=F0.nullspace();assert nu==2
    kernel=np.array(list(map(int,N.entries()))).reshape(4,4)[:,:2]
    for v,rows in G.items():
     vv=np.array(v,np.int64);Z=mod(np.column_stack([m0,vv]),p);X,r0=Z.rref()
     if r0>2:continue
     j=rows[0];L=np.vstack([u[starts[i]],u[starts[i]+1],u[starts[j]]])
     for I in combinations(range(4),3):
      assert not det(L[:,I].tolist());plane_tests+=1
     jj=next(h for h in range(4)if A0[j,:,h].any());f=pow(int(next(g for g in A0[j,:,jj]if g)),-1,p)
     dv=HF[:,j,:,jj]*f%p
     rr=np.array(list(map(int,X.entries())),np.int64).reshape(4,5)
     w=np.zeros(4,np.int64)
     for h in range(2):w[next(k for k in range(4)if rr[h,k])]=rr[h,4]
     assert np.array_equal(m0@w%p,vv)
     E.extend((kernel.T@(dv-qm@w).T%p).tolist());idx.append([a,side,i,j])
 er=mod(np.array(E,np.int64),p).rank()
 assert er==2
 GG=np.stack(GT).reshape(5,2304)
 ar=mod(np.vstack([GSn,GG]),p).rank()
 assert ar==146
 doc=dict(input_five_splice_sha=hashlib.sha256(Path('verify-D887-DPS48-five-parameter-splice.json').read_bytes()).hexdigest(),profile_tangent_sha=hashlib.sha256(kpin.read_bytes()).hexdigest(),
     repeated_line_minor_identities=fixed_ray_tests,rank2_plane_incidence_minor_identities=plane_tests,
     plane_incidence_constraints=idx,profile_preserving_tangent_dim=7,modular_plane_extra_rank=er,
     prime=p,physical_and_scaling_gauge_rank=141,rank_with_five_tangents=ar)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D888-DPS48-five-parameter-flag-germ.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),{k:v for k,v in doc.items()if k!='plane_incidence_constraints'})
def Qfix(z,j,i,side,p):
    # side 0: right base factor of mode j supplied by vertex j+1.
    v=(j+1)%3 if side==0 else j
    A=z['local_vertex_tapes'][v]
    P=A['R_channels'] if side==0 else A['L_channels']
    base=dict(next(L for k,L in P if k==[0,0]))
    r=z['channels_per_slot'];s=sum(r[:i])
    X=np.array([[base.get(4*(s+a)+b,0)for b in range(4)]for a in range(r[i])],np.int64)
    X=X*pow(A['scale'],-1,p)%p
    return X if side==0 else X.T

if __name__=='__main__':main()
