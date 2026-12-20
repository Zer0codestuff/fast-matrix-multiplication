#!/usr/bin/env python3
"""Check every small constant-rank guard and all its combinatorial labels."""
from collections import Counter
from itertools import permutations
import hashlib
import json
from near_strassen_fixture import NCL, check_seed, check_stencil, mat_rank


def run(n=256):
    assert n>20 and n&(n-1)==0
    W=[{(i+j)%n for j in range(6)} for i in range(n)]
    assert all(set.intersection(*(b for b in W if i in b))=={i} for i in range(n))
    B=Counter()
    for U in W:
        for i in U:
            for j in U:
                if i<j:B[i,j]+=1
    assert {q for q,w in B.items() if w==5}=={tuple(sorted((i,(i+1)%n))) for i in range(n)}
    S={0,1,3,6,10,15}
    assert [(a,t) for a in range(n) for t in (1,-1) if {(a+t*x)%n for x in S}==S]==[(0,1)]
    assert S-{0} not in [w-{0} for w in W]
    r=1;star={r*n+i for i in range(n) if i!=r}|{i*n+r for i in range(n) if i!=r}|{i*n+i for i in (2,3,4,5)}
    C=[[{i*n+i for i in w} for w in W],[{i*n+i for i in S}],[star]]
    P=[[(6,10,10),(6,10,11),(6,10,12)],[(11,6,10),(11,6,11),(11,6,12)]]
    PS=set(P[0]+P[1]);assert [t for t in permutations(range(3)) if {tuple(p[i] for i in t) for p in PS}==PS]==[(0,1,2)]
    fns=Counter(); A=[set(),set(),set()]; lens=[]; pg=[]
    for leg in range(2):
        for typ,bank in enumerate(C):
            profile=P[leg][typ]
            for F in bank:
                term=[]
                for m,d in enumerate(profile):
                    if m==leg:H=F
                    else:
                        a,b=divmod(fns[m,d],n-d-1);fns[m,d]+=1
                        assert a<n-d-1
                        H={i*n+i for i in range(1,d+1)}|{n+d+1+a,2*n+d+1+b}
                    assert all(mat_rank(H,n,p)==d for p in (2,3,5))
                    v=tuple(i for i in sorted(H) if i>=n)
                    assert v and v not in A[m];A[m].add(v)
                    term.append(len(H))
                lens.append(term);pg.append(profile)
    H=NCL([(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)],[1]*4+[2]*5)
    g=sum(a*b*c for a,b,c in lens); K=sum(abs(z) for z in H.base.values()); d=check_stencil(n,g+K)
    b=7**(n.bit_length()-1);assert d['minimum_residual_rank']>max(max(p) for p in PS)+1
    return dict(n=n,background_products=b,guard_products=len(lens),guard_coordinate_anchors=g,
                core_coordinate_anchors=K,compensation_products=15*(g+K),
                total_products=b+len(lens)+15*(g+K)+3*H.R,
                exact_strassen_brent_seed=check_seed(),whole_ordinary_coefficient_count=n**6,
                common_dihedral_stabilizers=1,guard_quotient_unique=[len(a) for a in A],
                profile_sha256=hashlib.sha256(repr(pg).encode()).hexdigest(),stencil=d)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True,separators=(',',':')))
