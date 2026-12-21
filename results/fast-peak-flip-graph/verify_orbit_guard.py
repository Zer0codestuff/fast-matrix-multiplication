#!/usr/bin/env python3
"""Small exact rank-band and physical gauge checks for fast-orbit guards."""
from itertools import permutations,product
from math import isqrt
import json


def smooth(side,n):
    primal=[j for j in range(2,side+1) if all(j%k for k in range(2,isqrt(j)+1))]
    seen={1}
    queue=[1]
    while queue:
        u=queue.pop()
        for p in primal:
            v=u*p
            if v<=n and v not in seen:
                seen.add(v);queue.append(v)
    return seen


def ranks(n,side,d):
    grid=isqrt(n-1)+1
    low=list(range(2,2+grid))
    mid=list(range(2+grid,2+2*grid))
    upper=n//8
    S=smooth(side,n)
    safe=[v for v in range(2+2*grid,upper) if all(abs(x-v)>d+1 for x in S)]
    assert len(safe)>=grid
    safe=safe[:grid]
    P=[]
    for i in range(n):
        u,v=divmod(i,grid)
        P.extend(((1,low[u],safe[v]),(mid[u],1,safe[v])))
    P=set(P)
    assert len(P)==2*n and max(max(x) for x in P)<upper
    perm=[t for t in permutations(range(3)) if {tuple(r[i] for i in t) for r in P}==P]
    assert perm==[(0,1,2)]
    print(json.dumps(dict(test='physical_profile_screen',n=n,seed_side=side,feature_d=d,profiles=len(P),
                          distinct_safe_ranks=len(safe),multiplicative_ranks=len(S),nontrivial_modes=0),
                     sort_keys=True,separators=(',',':')))


def rank(rows,p):
    piv={}
    for a in rows:
        a=list(a)
        for i,t in enumerate(a):
            if not t:continue
            if i not in piv:
                t=pow(t,-1,p)
                piv[i]=tuple(x*t%p for x in a)
                break
            z=piv[i]
            a=[(x-t*y)%p for x,y in zip(a,z)]
    return len(piv)


def shift_distance(n=24,d=4):
    fixtures=0
    min_rank=n
    for p in (2,3,5):
        for f in product(range(p),repeat=d):
            if not any(f):continue
            k=next(i for i,t in enumerate(f) if t)+1
            Z=[[f[j-i-1] if 1<=j-i<=d else 0 for j in range(n)] for i in range(n)]
            assert rank(Z,p)==n-k
            # Two rank-one offsets and two more arbitrary reserve placements.
            for i,j in ((0,0),(1,2),(n-2,n-1),(n-1,n-2)):Z[i][j]=(Z[i][j]+1)%p
            r=rank(Z,p);assert r>=n-d-4
            min_rank=min(min_rank,r);fixtures+=1
    print(json.dumps(dict(test='shift_stencil_rank_robustness',matrix_side=n,feature_width=d,
                          exact_rank_checks=2*fixtures,min_perturbed_rank=min_rank),
                     sort_keys=True,separators=(',',':')))


def diagonal_gauge():
    # Exact projective check over all 2x2 invertible pairs. Each axis guard
    # fixes its image and row; a fully nonzero row pins right-column scales.
    for p in (2,3,5):
        g=[a for a in product(range(p),repeat=4) if (a[0]*a[3]-a[1]*a[2])%p]
        good=0
        for L in g:
            for R in g:
                e=[[L[2*i+k]*R[2*k+j]%p for i in range(2) for j in range(2)] for k in range(2)]
                if (not e[0][0] or any(e[0][1:]) or not e[1][3] or any(e[1][:3])):continue
                assert not (L[1] or L[2] or R[1] or R[2])
                H=[L[0]*(R[j]+R[2+j])%p for j in range(2)]
                if H[0]!=H[1]:continue
                assert H[0] and R[0]==R[3]
                good+=1
        print(json.dumps(dict(test='projective_axis_and_tag_row',field=p,pairs=len(g)**2,compatible=good),
                         sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    ranks(4096,4,10)
    ranks(65536,8,10)
    shift_distance()
    diagonal_gauge()
