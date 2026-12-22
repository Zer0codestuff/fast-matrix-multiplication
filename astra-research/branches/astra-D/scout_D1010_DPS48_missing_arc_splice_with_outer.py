#!/usr/bin/env python3
"""Can the second middle-vertex palette path be spliced with both exact outer charts?"""
from pathlib import Path
import numpy as np,json
from itertools import product,combinations
from fractions import Fraction as Q
from flint import nmod_mat
from scout_D886_DPS48_splice_palettes import T as TB,chart,C,p
from verify_D873_DPS48_full_tangent import mod
def inv(U):return np.array(mod(U%p,p).inv().tolist(),np.int64)
def coef(x):
 a=Q(x);return a.numerator*pow(a.denominator,-1,p)%p
def main():
 E=json.loads(Path('verify-D922-DPS48-missing-profile-arc.json').read_bytes())['factors']
 def evalt(t):
  X=np.zeros_like(TB)
  for R in E:
   s,k=R['slot'],R['axis'];D=sum(coef(q)*pow(t,i,p)for i,q in enumerate(R['den']))%p
   if not D:return None
   A=[sum(coef(v)*pow(t,h,p)for h,v in enumerate(q))%p for q in R['num']]
   X[s,k]=np.array(A,np.int64).reshape(4,4)*pow(D*(1 if k==0 else 4),-1,p)%p
  return X
 def proj(A,a):
  return A[:32,a]@A[:32,(a+1)%3]@A[:32,(a+2)%3]%p
 B=[proj(TB,a)for a in range(3)]
 Id=np.eye(16,dtype=np.int64).reshape(16,4,4)
 I=[];J=[];L0=[];R0=[]
 for i in range(48):
  I.append([]);J.append([]);L0.append([]);R0.append([])
  for a in range(3):
   X=TB[i,a];d=1+(i>=32)
   ii=next(list(h)for h in combinations(range(4),d)if mod(X[list(h)],p).rank()==d)
   R=X[ii]
   jj=next(list(h)for h in combinations(range(4),d)if mod(R[:,list(h)],p).rank()==d)
   L=X[:,jj]@inv(R[:,jj])%p
   L0[i].append(L);R0[i].append(R);I[i].append(ii);J[i].append(jj)
 def recover(A,i,a,t):return A[i,a][:,J[i][a]]@inv(R0[i][a][:,J[i][a]])%p if t==0 else inv(L0[i][a][I[i][a],:])@A[i,a][I[i][a],:]%p
 Y=np.einsum('ti,tj,tk->ijk',*TB.reshape(48,3,16).transpose(1,0,2))%p
 for t in (2,3,9,17):
  Z=evalt(t)
  if Z is None:continue
  GG=[np.eye(4,dtype=np.int64)for i in range(3)]
  for a in (0,2):
   A0=proj(Z,a)
   K=(Id[:,None]@A0[None]-B[a][None]@Id[:,None]).reshape(16,512).T
   X,r=mod(K.copy()%p,p).nullspace();assert r==1
   GG[a]=np.array(X.tolist(),np.int64)[:,0].reshape(4,4)
  Z=(GG[0]@Z[:,0]@inv(GG[1])%p,GG[1]@Z[:,1]@inv(GG[2])%p,GG[2]@Z[:,2]@inv(GG[0])%p)
  Z=np.stack(Z,axis=1)
  failures=[]
  for a in (0,2):
   F=[]
   for i in range(48):
    b=(a-1)%3
    d=1+(i>=32)
    if mod(np.c_[L0[i][a],Z[i,a]]%p,p).rank()!=d:F.append((i,'col'))
    if mod(np.r_[R0[i][b],Z[i,b]]%p,p).rank()!=d:F.append((i,'row'))
   failures+=F
   print(t,a,'planes move',len(F),F[:8],flush=True)
  if failures:continue
  for x0,y0,x2,y2 in [(2,9,3,7),(0,0,3,7),(2,9,0,0)]:
   P0=chart(C[1],x0,y0);P2=chart(C[0],x2,y2)
   R=np.zeros_like(TB)
   for i in range(48):
    inv0=inv(L0[i][0][I[i][0],:]);inv1=inv(R0[i][1][:,J[i][1]])
    inv2=inv(L0[i][2][I[i][2],:]);invf=inv(R0[i][2][:,J[i][2]])
    K=inv2@Z[i,2][np.ix_(I[i][2],J[i][2])]@invf%p
    R[i,0]=recover(P0,i,0,0)@inv0@Z[i,0][I[i][0],:]%p
    R[i,1]=Z[i,1][:,J[i][1]]@inv1@recover(P2,i,1,1)%p
    R[i,2]=recover(P2,i,2,0)@K@recover(P0,i,2,1)%p
   V=np.einsum('ti,tj,tk->ijk',*R.reshape(48,3,16).transpose(1,0,2))%p
   print('spliced',t,(x0,y0,x2,y2),np.count_nonzero(V-Y),flush=True)
if __name__=='__main__':main()
