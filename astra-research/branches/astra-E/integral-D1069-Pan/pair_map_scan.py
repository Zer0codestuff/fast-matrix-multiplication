#!/usr/bin/env python3
"""Check D1069 outer maps for literally proportional grains or separable normalizations."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-rectangular'))
from core import *
from fractions import Fraction
from itertools import combinations, product
from collections import Counter

def value(V,x):
    return [sum(c*math.prod(t**a for t,a in zip(x,p))for p,c in terms) /
            math.prod(t**a*(t-1)**b for t,a,b in zip(x,e[::2],e[1::2]))
            if terms else 0 for e,terms in V]
def generic():
    possible=[set(combinations(range(48),2))for _ in range(3)]
    witnesses=[]
    for abc in [(3,5,7),(11,19,23)]:
        x=tuple(map(Fraction,abc));L=[[value(t[a],x)for t in S0]for a in range(3)]
        for a in range(3):
            Q=set()
            for s,t in possible[a]:
                A,B=L[a][s],L[a][t];j=next(i for i,v in enumerate(B)if v)
                if A[j] and all(x*B[j]==A[j]*y for x,y in zip(A,B)):Q.add((s,t))
            possible[a]&=Q
    return [sorted(a)for a in possible]
def direction(v):
    x=tuple(int(k)for k in v);i=next((k for k in x if k),0)
    if not i:return None
    d=math.gcd(*x)*(1 if i>0 else -1)
    return tuple(k//d for k in x)

if __name__=='__main__':
    import math
    G=generic();print('generic',G,flush=True)
    data=[]
    for a,b,c in [(2,2,2),(2,2,3),(2,3,3),(3,3,3),(2,4,4),(3,4,4),(4,4,4)]:
      for g in product(range(4),repeat=3):
        F,mm=expanded((a,b,c),[a[:1]for a in classic((a,b,c))],g,True)
        M=[mm[t]for t in range(3)]
        out=[[],[],[]]
        prop=[[],[],[]]
        for j,m in enumerate(M):
            # For A(t), tensor maps virtual rows, cols across physical outer blocks.
            keys=defaultdict(list)
            for i,(V,_) in enumerate(m):
                keys[direction(V.ravel())].append(i)
            out[j]=[z for z in keys.values()if len(z)>1]
            # Inverse-normalize by a shared invertible physical piece to test also
            # arbitrary invertible transforms on the whole inner coordinate space.
            # Equality of kernels is tested by rank of stacked maps mod a good prime.
            shape=dims((a,b,c))[j]
            c0=shape[0]*shape[1]
            for s,t in combinations(range(48),2):
                U=m[s][0];V=m[t][0]
                mask1=np.any(U,axis=0);mask2=np.any(V,axis=0)
                if not np.array_equal(mask1,mask2):continue
                Z=np.concatenate((U,V),axis=0)%65521
                d0=0
                for k in range(Z.shape[1]):
                    d=np.flatnonzero(Z[d0:,k])
                    if not d.size:continue
                    i=d0+int(d[0]);Z[[i,d0]]=Z[[d0,i]]
                    Z[d0]=Z[d0]*pow(int(Z[d0,k]),-1,65521)%65521
                    Z[d0+1:]=(Z[d0+1:]-Z[d0+1:,k,None]*Z[d0])%65521
                    d0+=1
                    if d0>c0:break
                if d0==c0:prop[j].append((s,t))
        if any(out)or any(prop):print((a,b,c),g,out,'mod kernel',prop,flush=True)
        data.append(dict(shape=(a,b,c),g=g,proportional=out,candidate_same_kernel=prop))
    (H/'pair-map-scan.json').write_text(json.dumps(dict(generic_possible=G,rows=data),indent=2)+'\n')
