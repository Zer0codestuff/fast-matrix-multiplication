#!/usr/bin/env python3
"""Exact nilpotent-completion prerequisite for any parabolic graded iso of a near tape."""
import json,itertools
import numpy as np
p=3
path="C-FMM-1008-width4-corner-F3-near-state.json"
W=json.load(open(path)); assert W["h"]==0 and W["fit"][0]==0
A=sorted({10*i+j for i in range(1,3)for j in range(1,5)}-{11})
B=[10*i+j for i in range(1,5)for j in range(1,3)]
C=[10*i+j for i in range(1,3)for j in range(1,3)]
shape=tuple(map(len,(A,B,C)))
target=np.zeros(shape,dtype=np.int16)
for i,a in enumerate(A):
 for j,b in enumerate(B):
  for k,c in enumerate(C):
    target[i,j,k]=int(a%10==b//10 and a//10==c//10 and b%10==c%10)
state=[[np.asarray(z,dtype=np.int16)for z in q] for q in W["state"]]
F=(sum(np.einsum("i,j,k->ijk",*T)for T in state)-target)%p
def loc(i,k,j):
 return 8*(i-1)+2*(k-1)+j-1
M=np.zeros((16,16),dtype=np.int16)
D=[]
for a,b,c in itertools.product(range(len(A)),range(len(B)),range(len(C))):
    v=F[a,b,c]
    if v:
       x,y,z=A[a],B[b],C[c]
       row=loc(x//10,y//10,z%10);col=loc(z//10,x%10,y%10)
       assert M[row,col]==0
       M[row,col]=v
       D.append((x,y,z,row,col,int(v)))
assert len(D)==np.count_nonzero(M)
def rank(E):
    E=E.copy();r=0
    for j in range(E.shape[1]):
        Q=np.flatnonzero(E[r:,j])
        if not len(Q):continue
        k=int(Q[0])+r
        E[[r,k]]=E[[k,r]]
        E[r]=E[r]*int(E[r,j])%3
        v=E[r+1:,j].copy()
        E[r+1:]=(E[r+1:]-v[:,None]*E[r,None])%3
        r+=1
        if r==E.shape[0]:break
    return r
P=np.eye(16,dtype=np.int16)
R0=P[:,:8]
Q=R0
R=R0
for i in range(16):
    Q=M@Q%3;R=np.concatenate((R,Q),axis=1)
    P=M@P%3
r=rank(R);z=rank(np.concatenate((R,P),axis=1))
print("nonzero error entries",len(D),"reachable span dim",r,"span plus M^16 dim",z)
assert (r,z)==(10,12)
print("induced operator on quotient is not nilpotent; impossibility survives F3 extensions")
