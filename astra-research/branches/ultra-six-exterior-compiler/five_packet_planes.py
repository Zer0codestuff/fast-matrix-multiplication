#!/usr/bin/env python3
"""Census of 5-slot (2,3) pair hyperplanes, including nondecomposable omissions."""
from five_to_ten import *
from packet20_crop import rref
from residual_packets import hyperplane,normalize_space
from release_pair_quotient import mask
from itertools import combinations
from functools import lru_cache

def span(T,I,h):
    N=[dict(T[i][1][h])for i in I];R=subspace(N);return R
def contains(V,A):return not pivot_reduce(dict(V),A,None)[0]
def census(T):
    Z=[]
    for h in range(3):
        for k in range(3):
            if k==h:continue
            R=[];H=set();U=[g[h]for w,g in T];V=[g[k]for w,g in T]
            for i,j in combinations(range(len(T)),2):
                A=span(T,(i,j),h)
                if len(A)!=2:continue
                K=tuple((a,tuple(sorted(v.items())))for a,v in A.items())if False else tuple((a,tuple(sorted(v[0].items())))for a,v in A.items())
                if K in H:continue
                H.add(K)
                I=tuple(l for l,w in enumerate(U)if contains(w,A))
                if len(I)<5:continue
                for X in combinations(I,3):
                    B0=span(T,X,k)
                    if len(B0)!=3:continue
                    J=tuple(l for l in I if contains(V[l],B0))
                    if len(J)>=5:R.append(J)
            for J0 in sorted(set(R)):
                for J in combinations(J0,5):
                    A,p=normalize_space([[Q(dict(U[i]).get(j,0))for j in range(25)]for i in J])
                    C,q=normalize_space([[Q(dict(V[i]).get(j,0))for j in range(25)]for i in J])
                    if (len(p),len(q))!=(2,3):continue
                    M=[[dict(U[i]).get(a,0)*dict(V[i]).get(b,0)for a in p for b in q]for i in J]
                    H,r=hyperplane(M)
                    if len(H)!=6:continue
                    Z.append(dict(modes=[h,k],labels=J,normal_rank=r,normal=list(map(str,H))))
    return Z

if __name__=='__main__':
    new=True
    if len(sys.argv)>1 and sys.argv[1]=='all':
        from group_rectangle_v3 import bank
        items=[(f,T)for f,T in bank()]
    else:items=[]
    seen=set()
    for f in sorted(D.glob('5x5x5_r93*.fmm.gz')):
        d,T=e.load(f);e.verify(d,T);items.append((f,normalize(T)))
    for f,T in items:
        S=frozenset(T)
        if S in seen:continue
        seen.add(S);print(json.dumps(dict(seed=f.name,hits=census(T))),flush=True)
