#!/usr/bin/env python3
import numpy as np
import sys
import json
from itertools import combinations_with_replacement
from pathlib import Path
D=np.array(list(combinations_with_replacement(range(16),2)));d0,d1=D.T;M=len(D)
F=np.load('scout-D837-balanced-marked-sixth-support-0.npz');den=F['den'];mult=F['mult'];Hraw=[F['h'+str(i)]for i in range(392)];R=[];Hs=[];H0=[]
for j,h in enumerate(Hraw):
 mask=(d0[h//M]//4==0)&(d1[h//M]//4==0)&(d0[h%M]%4==0)&(d1[h%M]%4==0)
 if np.any(mask):
  Hs.append(h[mask]);H0.append(F['b'+str(j)][np.ix_(mask,mask)]);R.append(j)
print('restricted',len(Hs),sum(map(len,Hs)),flush=True)
P=[];W=[];ks=[]
for h,P0 in zip(Hs,H0):
 u=h//M; v=h%M
 a,b=D[u].T;c,d=D[v].T
 def key(a,b):
  a,b=np.broadcast_arrays(a,b)
  xx=np.sort(np.array([a//16,a%16,b//16,b%16]),axis=0)
  return xx[0]*4096+xx[1]*256+xx[2]*16+xx[3]
 w=mult[h][:,None]*mult[h][None,:]
 ks.append((key((16*a+b)[:,None],(16*a+b)[None,:])*65536+key((16*c+d)[:,None],(16*c+d)[None,:])).reshape(-1)); W.append(np.sqrt(w.reshape(-1)))
 P.append((P0*w).reshape(-1))
K0=np.concatenate(ks);orig,ii=np.unique(K0,return_inverse=True);num=np.zeros(len(orig),np.int64);np.add.at(num,ii,np.concatenate(P));off=np.r_[0,np.cumsum([len(x)for x in ks])]
ref=num/float(den);W=np.concatenate(W);norm=np.bincount(ii,W*W,minlength=len(ref))
# Affine Gram slices normalize the monomial coefficient by squared sum of the lifted basis factors.
def aff(x):
 old=np.bincount(ii,x*W,minlength=len(ref)); return x+((ref-old)/norm)[ii]*W

def err_cone(x,cap,fix):
 out=x.copy();err=.0
 for j,h in enumerate(Hs):
  n=len(h);D=x[off[j]:off[j+1]].reshape(n,n)
  if np.max(np.diag(D)+np.sum(abs(D),axis=1)-abs(np.diag(D)))<=cap:continue
  q,V=np.linalg.eigh(D)
  err=max(err,q[-1])
  if fix and q[-1]>cap:
   I=q>cap
   Z=(V[:,I]*(q[I]-cap)[None,:])@V[:,I].T
   out[off[j]:off[j+1]]-=Z.reshape(-1)
 return out,err

start=np.concatenate([a.reshape(-1)for a in H0]);cur=aff(start*W/float(den))
cap=float(sys.argv[1])if len(sys.argv)>1 else .955
best=10.
for ct in range(201):
 X=aff(cur);
 if ct%10==0 or ct<6:
  emin=err_cone(X,cap,False)[1];print(ct,emin,flush=True)
  if emin<best:
   best=emin
   np.save('scout-D837-core-cone-projection.npy',X)
  if emin<=cap+.0001:break
 Y,_=err_cone(2*X-cur,cap,True)
 cur+=Y-X
