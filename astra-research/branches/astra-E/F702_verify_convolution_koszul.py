#!/usr/bin/env python3
"""Replay boundary-format convolution for small a,b, independent of AG notation."""
import json
from itertools import combinations
def matrix(a,b):
    q=a+b-1;p=a-1
    H=list(combinations(range(q),p));L=list(combinations(range(q),p+1));keys={z:k for k,z in enumerate(L)}
    N=len(H)*b;assert N==len(L)*a
    A=[[0]*N for _ in range(N)]
    for j in range(b):
        for k,h in enumerate(H):
            for i in range(a):
                s=i+j
                if s in h:continue
                l=tuple(sorted(h+(s,)))
                A[i*len(L)+keys[l]][j*len(H)+k]=(-1)**sum(x<s for x in h)
    return A
def determinant(A):
    A=[x[:] for x in A]
    last=1; sign=1
    for i in range(len(A)-1):
        ind=next((k for k in range(i,len(A)) if A[k][i]),None)
        if ind is None:return 0
        if ind!=i:A[ind],A[i]=A[i],A[ind];sign*=-1
        z=A[i][i]
        for j in range(i+1,len(A)):
            v=A[j][i]
            for k in range(i+1,len(A)):
                v0=A[j][k]*z-v*A[i][k];assert v0%last==0
                A[j][k]=v0//last
            A[j][i]=0
        last=z
    return sign*A[-1][-1]
xs=[]
for a in range(2,6):
    for b in range(2,7):
        M=matrix(a,b)
        if len(M)>480:continue
        d=determinant(M)
        assert abs(d)==1
        xs.append(dict(a=a,b=b,m=len(M),det=d))
print(json.dumps(xs,indent=2))
