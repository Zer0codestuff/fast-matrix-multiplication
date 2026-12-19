#!/usr/bin/env python3
"""Intrinsic rank profiles of all slices, to accelerate tensor-isomorphism transfers."""
from pair49_shrink import *
from itertools import product
from random import Random

def raw(D,m):
    T=D['terms'];R=D['rank_type'];a,b=(m+1)%3,(m+2)%3
    F0=[xor_words(sum(t[b]<<(j*R[b]) for j in bits(t[a])) for t in T if t[m]>>k&1) for k in range(R[m])]
    F=[0]*(1<<R[m]);rank=[0]*len(F);mask=(1<<R[b])-1
    for u in range(1,len(F)):
        j=u&-u;F[u]=F[u^j]^F0[j.bit_length()-1]
        q=F[u];b0=[0]*R[b];rc=0
        for i in range(R[a]):
            v=q&mask;q>>=R[b]
            while v:
                k=v.bit_length()-1
                if b0[k]:v^=b0[k]
                else:b0[k]=v;rc+=1;break
        rank[u]=rc
    return F,rank

def hist(r):return tuple(sorted(Counter(r).items()))

def colors(r,w):
    import numpy as np
    y=np.arange(len(r),dtype=np.int16)
    a=np.asarray(r,dtype=np.int16)
    x=a*w
    return [(v,tuple(map(int,np.bincount(x+a[y^i],minlength=w*w)))) for i,v in enumerate(r)]

def signature(Z,refine=False):
    L=[]
    for m in range(3):
        F,r=raw(Z,m);s=hist(r)
        if refine:
            s=(s,tuple(sorted(Counter(colors(r,max(r)+1)).items())))
        L.append((Z['rank_type'][m],s))
    return tuple(sorted(L))

def main():
    F=json.loads((H/'pair49_deep_removals_classified_n13_unpeeled.json').read_text())
    t=time.monotonic();P0=defaultdict(list)
    for i,d in enumerate(F):
        P0[signature(d)].append(i)
        if i%100==99:print('raw',i+1,len(P0),round(time.monotonic()-t,1),flush=True)
    ct=Counter(map(len,P0.values()))
    print('raw histogram',dict(sorted(ct.items())),flush=True)
    R=[]
    for L in P0.values():
        if len(L)==1:R.append(L);continue
        X=defaultdict(list)
        for i in L:X[signature(F[i],True)].append(i)
        R+=X.values()
    ct=Counter(map(len,R))
    print('refined histogram',dict(sorted(ct.items())),flush=True)
    (H/'pair49_n13_tensor_invariant_clusters.json').write_text(json.dumps(sorted(R,key=lambda q:(-len(q),q)),separators=(',',':'))+chr(10))

if __name__=='__main__':main()
