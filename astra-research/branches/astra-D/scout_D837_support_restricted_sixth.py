#!/usr/bin/env python3
import numpy as np
import sys
from itertools import permutations,product
from verify_D827_DPS48_exact_fourth_twirl import set_up, transposition, apply, perms, D, P, M, load, sms, Path

def main():
 H,K,J=set_up();T=load();I=list(range(4));
 U,B,W=[np.array([v[i] for v in T],object) for i in range(3)]
 for Z in [U,4*B,4*W]:assert all(x.denominator==1 for x in Z.flat)
 U=np.asarray(U,np.int64);B=np.asarray(4*B,np.int64);W=np.asarray(4*W[:,[4*q+p for p,q in product(range(4),repeat=2)]],np.int64)
 n0=(U*U).sum(axis=1);n1=(B*B).sum(axis=1);L=U
 U=U[:,P[:,0]]*U[:,P[:,1]];B=B[:,P[:,0]]*B[:,P[:,1]]
 T1=list(permutations(range(4)))
 for a0 in [0,1]:
  A=[np.zeros((len(h),len(h)),np.int64)for h in H];R=0
  for p,q,s,r in product(range(4),repeat=4):
   if (r==p)!=(a0==0):continue
   rr=next(z for z in T1 if z[0]==p and z[a0]==r); F=perms(rr,transposition(0,s),transposition(0,q));R+=1
   w=W[:,4*p+q]**6*n0*n1*(L[:,4*r+s]!=0)
   if np.max(w)==0:continue
   for a,h in zip(A,H):
    b=F[h]; X=U[:,b//M]*B[:,b%M]
    a+=X.T@(w[:,None]*X)
  assert R in (64,192)
  assert max(np.max(abs(a)) for a in A)<(1<<48)
  den=R*4**12
  for axis,begin in [(0,a0+1),(1,1),(2,1)]:
   for end in range(begin+1,4):
    R=[a.copy() for a in A]
    for pos in range(begin,end):
     z=[I,I,I];z[axis]=transposition(pos,end)
     for a,b in zip(R,apply(A,H,K,J,perms(*z))):a+=b
    A=R;den*=end-begin+1
  assert den==24**3*4**12
  mult=np.array([1+(a!=b)for a,b in D],np.int64);mult=(mult[:,None]*mult[None,:]).reshape(-1)
  print('class',a0,'raw bound',max(np.linalg.eigvalsh(a*np.sqrt(mult[h])[:,None]*np.sqrt(mult[h])[None,:]/den)[-1]for h,a in zip(H,A)),flush=True)
  np.savez(f'scout-D837-marked-sixth-support-{a0}.npz',den=den,mult=mult,**{'b'+str(j):a for j,a in enumerate(A)},**{'h'+str(j):h for j,h in enumerate(H)})
if __name__=='__main__':main()
