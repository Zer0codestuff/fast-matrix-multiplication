#!/usr/bin/env python3
"""Verify four eigenline sectors for all 144 D1046 leaf planes over F4."""
from pathlib import Path
from itertools import product
from functools import reduce
from operator import xor
from hashlib import sha256
import json
import numpy as np
def mul(x,y):
    if not x or not y:return 0
    if x==1:return y
    if y==1:return x
    if x!=y:return 1
    return x^1
def mm(A,B):
    return [[mul(A[i][0],B[0][j])^mul(A[i][1],B[1][j])for j in range(2)]for i in range(2)]
def inverse(B):
    a,b=B[0];c,d=B[1];t=mul(a,d)^mul(b,c)
    assert t
    U=[[mul(mul(t,t),d),mul(mul(t,t),b)],[mul(mul(t,t),c),mul(mul(t,t),a)]]
    assert mm(U,B)==[[1,0],[0,1]]
    return U
def rank(V):
    V=[v.copy()for v in V];r=0
    for j in range(len(V[0])):
        i=next((k for k in range(r,len(V))if V[k][j]),None)
        if i is None:continue
        V[r],V[i]=V[i],V[r]
        t=mul(V[r][j],V[r][j]);V[r]=[mul(t,x)for x in V[r]]
        for k in range(r+1,len(V)):
            b=V[k][j]
            V[k]=[x^mul(b,y)for x,y in zip(V[k],V[r])]
        r+=1
        if r==len(V):break
    return r
# T=[[0,-1],[1,1]], mod2 eigenvectors (1,t).
S=[[1,1],[2,3]];Sn=inverse(S)
assert mm(mm(Sn,[[0,1],[1,1]]),S)==[[2,0],[0,3]]
G=np.loadtxt('D1048-planes.in',dtype=np.int64).ravel().reshape(3,48,4,16,2,2)%2
V=[]
for a in range(3):
    mode=[]
    for h in range(48):
        X=[[[[v for v in U]for U in mm(mm(Sn,M.tolist()),S)]for M in row]for row in G[a,h]]
        Ks=[]
        for i,j in product(range(2),repeat=2):
            B=[[Z[i][j]for Z in L]for L in X]
            r=rank(B)
            if r!=1:
                # The W output may be transposed gauge; check its alternative.
                if a<2:raise AssertionError((a,h,i,j,'rank',r))
                Y=[m for m in zip(*S)];Y=[list(m)for m in Y];Yn=inverse(Y)
                X=[[mm(mm(Y,M.tolist()),Yn)for M in row]for row in G[a,h]]
                B=[[Z[i][j]for Z in L]for L in X]
                assert rank(B)==1,(a,h,i,j,rank(B))
            Ks.append(next(v for v in B if any(v)))
        U=[sum(v<<(2*k)for k,v in enumerate(t))for t in Ks]
        # Verify the full four-row plane has rank 4; disjoint support and
        # this rank jointly prove that it is the direct sum of the four rays.
        assert rank([[m[i][j]for m in K for i,j in product(range(2),repeat=2)]for K in X])==4
        mode.append(U)
    V.append(mode)
raw='\n'.join(' '.join(map(str,v))for r in V for v in r)+'\n'
Path('D1114-D1046-f4-four-sector-rays.in').write_text(raw)
print('f4 sectors checked',3*48*4,'sha',sha256(raw.encode()).hexdigest())
