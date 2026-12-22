#!/usr/bin/env python3
"""Certify a four-parameter exact splice in 64 physical channels."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations,product
from math import lcm
import numpy as np
from sympy import Matrix
import json,hashlib
from verify_D823_DPS48_stochastic_rounding_variance import load
from replay_D881_surface_and_arithmetic import csum

def saved(Z):
 return [[list(k),[[i,int(v)]for i,v in enumerate(x.reshape(-1))if v]]for k,x in sorted(Z.items())]
def SHA(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 P=['verify-D881-DPS48-fixed-U-rational-surface.json','verify-D883-DPS48-fixed-V-explicit-rational-surface.json']
 C=list(map(lambda p:json.loads(Path(p).read_bytes()),P))
 D=[{tuple(k):int(c) for k,c in z['denominator']}for z in C]
 m=[z.get('numerator_integer_scale',4) for z in C]
 T=[[Matrix(4,4,[Q(u)for u in t])for t in k]for k in load()]
 r=[];E=[];F=[];I=[];J=[]
 for i,(_,_,W) in enumerate(T):
  rr=W.rank();assert rr==1+(i>=32);r.append(rr)
  ii=next(list(h)for h in combinations(range(4),rr)if W[list(h),:].rank()==rr)
  R=W[ii,:];jj=next(list(h)for h in combinations(range(4),rr)if R[:,list(h)].rank()==rr)
  L=W[:,jj]*R[:,jj].inv()
  assert L*R==W
  F.append(R);E.append(L);I.append(ii);J.append(jj)
 print('channels',sum(r),flush=True)
 Ms=[]
 for j in range(2):
  z=C[j];k0=z['working_order'].index(2);k1=1-k0
  W={};M={}
  for k,sp in z['numerator']:
   x=[0]*1536
   for a,v in sp:x[a]=v
   W[tuple(k)]=[Matrix(4,4,x[32*i+16*k0:32*i+16*k0+16])/m[j] for i in range(48)]
   M[tuple(k)]=[Matrix(4,4,x[32*i+16*k1:32*i+16*k1+16])/m[j] for i in range(48)]
  L={}
  for k,Z in W.items():
   H=[]
   for i,w in enumerate(Z):
    if j==0:
     v=w[:,J[i]]*F[i][:,J[i]].inv()
     assert v*F[i]==w
    else:
     v=E[i][I[i],:].inv()*w[I[i],:]
     assert E[i]*v==w
    H.append(v)
   L[k]=H
  assert L[0,0]==(E if j==0 else F)
  mm=lcm(*(Q(v).denominator for seq in M.values()for A in seq for v in A))
  ll=lcm(*(Q(v).denominator for seq in L.values()for A in seq for v in A))
  S={k:np.array([[int(v*mm)for v in A]for A in W],np.int64).reshape(48,16) for k,W in M.items()}
  N={}
  for k,Y in L.items():
   if j==0:Y=[A.T for A in Y]
   N[k]=np.array([[int(v*ll)for v in row]for A in Y for row in A.tolist()],np.int64)
  irep=[i for i in range(48)for t in range(r[i])]
  B={};b2=int(np.max(np.abs(list(S.values()))))*int(np.max(np.abs(list(N.values()))))*len(S)*len(N);assert b2<2**62
  for (a,b),A in S.items():
   for (c,d),Y in N.items():
    k=(a+c,b+d)
    if k not in B:B[k]=np.zeros((64,64),np.int64)
    B[k]+=np.column_stack([A[irep,i][:,None]*Y for i in range(16)]).T
  print('side',j,'scale',mm*ll,'polys',len(B),'accum-bound',b2,flush=True)
  Ms.append((B,mm*ll,S,N,mm,ll))
 E0=np.zeros((64,64),np.int64)
 for a,b,c in product(range(4),repeat=3):
  E0[(4*b+c)*4+c,(4*a+b)*4+a]=1
 d0,d1=map(lambda d:csum(d,d),D);u,v=Ms[0][1],Ms[1][1]
 X,Y=Ms[0][0],Ms[1][0]
 Mx=max(int(np.max(np.abs(A)))for A in X.values())
 My=max(int(np.max(np.abs(A)))for A in Y.values())
 bound=64*Mx*My+u*v*max(map(abs,d0.values()))*max(map(abs,d1.values()))
 assert bound<2**62
 a0=set(X)|set(d0);a1=set(Y)|set(d1)
 O=np.zeros((64,64),np.int64)
 for k,l in product(sorted(a0),sorted(a1)):
  assert np.array_equal(X.get(k,O)@Y.get(l,O).T,E0*(d0.get(k,0)*d1.get(l,0)*u*v))
 doc=dict(source_pins=[(q,SHA(q))for q in P],channels=r,formula='U=B, V=A, W=L(A)R(B), all four variables independent',
    monomial_counts=[len(a0),len(a1)],int64_absolute_accumulator_bound=bound,exact_scalar_brents=4096*len(a0)*len(a1),
    component_tapes=[dict(other_leg_scale=mm,inner_weight_scale=ll,other_leg=saved(S),inner=saved(N))for B,h,S,N,mm,ll in Ms])
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D886-DPS48-four-parameter-splice.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),len(a0)*len(a1)*4096,bound)
if __name__=='__main__':main()
