#!/usr/bin/env python3
"""Exact finite witness for H^0(N(1)) in generic compression; report dimensions."""
import sys
import numpy as np
from random import Random
p=101
def rk(A):
 A=A.copy()%p;r=0
 for j in range(A.shape[1]):
  z=np.flatnonzero(A[r:,j])
  if len(z)==0:continue
  i=int(z[0])+r;A[[i,r]]=A[[r,i]]
  a=pow(int(A[r,j]),-1,p);A[r,:]=a*A[r,:]%p
  A[r+1:]=(A[r+1:]-A[r+1:,j:j+1]*A[r:r+1])%p
  r+=1
  if r==A.shape[0]:break
 return r
def trial(t,seed):
 rng=Random(seed);N=2*t
 mat=lambda a,b:np.array([[rng.randrange(p) for j in range(b)] for i in range(a)],dtype=np.int64)
 H=mat(N,t);J=mat(t,N)
 P=np.concatenate((np.eye(N,dtype=np.int64),H),axis=1)
 Q=np.concatenate((np.eye(N,dtype=np.int64)-H@J,J),axis=0)%p
 assert ((P@Q-np.eye(N,dtype=np.int64))%p==0).all()
 # via bottom rows, identify defect space ker P= {(-H u,u)}.
 E=((np.concatenate((np.zeros((t,N),dtype=np.int64),np.eye(t,dtype=np.int64)),axis=1)-J@P)%p)
 G=[(E@np.diag(mat(1,3*t)[0])@Q)%p for _ in range(3)]
 T=np.zeros((6*t,3*N),dtype=np.int64);r=0
 for i in range(3):
  for j in range(i,3):
   T[r:r+t,j*N:(j+1)*N]=G[i]
   if i!=j:T[r:r+t,i*N:(i+1)*N]=G[j]
   r+=t
 return 6*t-rk(T)
for t in range(1,13):
 print(t,[trial(t,100*t+j)for j in range(6)])
