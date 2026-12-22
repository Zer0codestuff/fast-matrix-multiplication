#!/usr/bin/env python3
"""Track the known exact five-parameter splice into the triple exterior exceptional point."""
from pathlib import Path
import numpy as np,json
from itertools import product
from flint import fmpq as Q,fmpq_poly
from collections import Counter

def arr(X,shape):
 A=np.empty(shape,object)
 for k,v in enumerate(X):A.flat[k]=v
 return A
def poly(M):return fmpq_poly(M)
def val(F):return next((i for i in range(len(F))if F[i]),10**6)
def valm(A):return min(val(f)for f in A.flat)
def power(m):return poly([0]*m+[1])
def slow(f,i):return f[i] if i>=0 else Q(0)

def main():
 P=Path('verify-D887-DPS48-five-parameter-splice.json');J=json.loads(P.read_bytes())
 r=J['channels_per_slot'];cuts=np.r_[0,np.cumsum(r)]
 def build(x0,x2,e0,e2,e1=0,c0=Q(1),c2=Q(1),c1=Q(1)):
  L=[];R=[];D=[]
  for a,X in enumerate(J['local_vertex_tapes']):
   Y=1 if a==1 else (e0 if a==0 else e2);x=x0 if a==0 else x2
   DD=J['denominators'][a]
   if a==1:
    T=poly([-2])+c1*power(e1)if e1 else poly([-2])
    def spell(k):return T**k[0]
   else:
    # Each input is homogeneous-clipped from the same raw degree in old y.
    m=max(k[1]for rr in (X['L_channels'],X['R_channels'],DD)for k,v in rr)
    def spell(k):return Q(x)**k[0]*(c0 if a==0 else c2)**k[1]*power(Y*(m-k[1]))
   D.append(sum(spell(k)*v for k,v in DD)*X['scale'])
   for dest,key in [(L,'L_channels'),(R,'R_channels')]:
    M=[poly([])for _ in range(256)]
    assert cuts[-1]==64
    for k,W in X[key]:
     h=spell(k)
     for i,v in W:M[i]+=h*v
    dest.append(arr(M,(64,4)))
  Z=[];E=[]
  for a in range(3):
   b=(a+1)%3
   Z.append([L[a][cuts[i]:cuts[i+1]].T@R[b][cuts[i]:cuts[i+1]]for i in range(48)])
   E.append(D[a]*D[b])
  vals=[]
  for i in range(48):
   v=[valm(Z[a][i])-val(E[a])for a in range(3)]
   vals.append(v)
  return Z,E,vals,D
 from scout_D991_DPS48_triple_exceptional_slope_orbit import ex
 from flint import fmpq_mat
 D0=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_bytes())['axes']
 E0=np.eye(16,dtype=np.int64).astype(object).reshape(16,4,4)
 def qinv(A):
  Q0=fmpq_mat(4,4,list(A.flat)).inv()
  return arr(Q0.entries(),(4,4))
 def canon(Z,E,r):
  P=[];G=[]
  for a in range(3):
   S=[]
   for i in range(32):
    Q0=[arr((f[val(E[b])]/E[b][val(E[b])]for f in Z[b][i].flat),(4,4))for b in (a,(a+1)%3,(a+2)%3)]
    S.append(Q0[0]@Q0[1]@Q0[2])
   V=np.stack(S);W=ex(a,r[a],D0)
   M=(E0[:,None]@V[None]-W[None]@E0[:,None]).reshape(16,512).T
   F,u=fmpq_mat(512,16,list(M.flat)).rref();assert u==15
   piv=[next(j for j in range(16)if F[i,j])for i in range(15)];n=next(j for j in range(16)if j not in piv)
   V=[Q(0)]*16;V[n]=Q(1)
   for i,j in enumerate(piv):V[j]=-F[i,n]
   B=arr(V,(4,4));G.append(B)
   assert fmpq_mat(4,4,V).det()
  return G
 def v2(x):
  if not x:return 10000
  a,b=abs(int(x.numerator)),int(x.denominator)
  return int((a&-a).bit_length()-(b&-b).bit_length())
 def series(u,D,d,K):
  a=val(u);b=val(D)
  if a==10**6:return [Q(0)]*(K+1)
  A=[]
  for n in range(K+1):
   v=(u[d+b+n] if d+b+n>=0 else Q(0))-sum(D[b+k]*A[n-k]for k in range(1,n+1))
   A.append(v/D[b])
  return A
 trials=[]
 Z,E,V,D=build(0,-2,1,1,0);r=[Q(1),Q(-1),Q(1)]
 G=canon(Z,E,r);I=[qinv(A)for A in G]
 for z0,z2,z1 in product(range(-4,5),range(-4,5),[None,-4,-2,0,2,4]):
  x0,x2,e0,e2,e1=0,-2,1,1,int(z1 is not None)
  c0,c2,c1=[Q(2)**z for z in [z0,z2,z1 or 0]]
  Z,E,V,D=build(x0,x2,e0,e2,e1,c0,c2,c1)
  B=[]
  for i in range(48):
   V0=[]
   for a in range(3):
    M=G[a]@Z[a][i]@I[(a+1)%3];d=valm(M)-val(E[a]);assert d==V[i][a]
    V0.append([d,M])
   B.append(V0)
  V0=[]
  for i in range(48):
   V1=[];v=sum(u for u,M in B[i]);assert v<=0
   for a,(u,M) in enumerate(B[i]):
    S=[series(f,E[a],u,-v) for f in M.flat]
    V1.append([min(v2(x[k])for x in S)for k in range(1-v)])
   V0.append(V1)
  ranking=[]
  for k in range(-9,10):
   old=[]
   for i in range(48):
    tot=0
    for a,(v,M) in enumerate(B[i]):
     tot+=min(u+k*(v+j)for j,u in enumerate(V0[i][a]))
    old.append(tot)
   ranking.append([k,min(old[:32]),min(old[32:]),sum(int(v<0)for v in old[32:])])
  best=max(ranking,key=lambda h:(min(h[1:3]),-h[3]))
  print(z0,z2,z1,'best rescale',best,flush=True)
  trials.append(dict(parameters=[z0,z2,z1],slopes=list(map(str,r)),
     exterior_and_core_truncated_coefficient_minima=V0,scaling_frontier=ranking))
 out=dict(trials=trials,scope='Truncated factorwise-integrality test under constant physical alignment and 2-adic scale of the formal parameter.')
 f=Path('scout-D996-DPS48-independent-parameter-valuations.json');f.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
