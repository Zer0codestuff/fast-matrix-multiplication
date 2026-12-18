#!/usr/bin/env python3
"""Exact rank of the binary matrix pencil which vanishes on all native C directions."""
from pathlib import Path
import itertools,json
from residual_structure import *
def span(V):
    S={0}
    for v in V:S|={v^w for w in S}
    return S
def basis(S):
    return [v for v,_ in system(S).values()]
def flats(S,k):
    if k==1:return [(v,) for v in sorted(S-{0})]
    F={}
    for a,b in itertools.combinations(sorted(S-{0}),2):
        F.setdefault(tuple(sorted([a,b,a^b])),(a,b))
    return list(F.values())
def matrix(rr,cc,a,b):
    return [mix(rr,(a if c&1 else 0)^(b if c&2 else 0)) for j in range(8) for c in [sum(((v>>j)&1)<<i for i,v in enumerate(cc))]]
def simplify(K,R):
    return [a^b for a,b in zip(K,R)]
if __name__=='__main__':
    D=Path(__file__).resolve().parent
    for n in ('4x4x4_48_201','4x4x4_48_canonical'):
        T=json.loads((D/(n+'_residual_8cube.json')).read_text())['residual']
        S=slices(T,2);I=[choose_comb(S,x) for x in (32,128,160)]
        M,N=I[:2];assert all(rank(v)==4 for v in I)
        R=span(M)&span(N);C=span(mat_trans(M))&span(mat_trans(N))
        rr,cc=basis(R),basis(C);assert len(rr)==len(cc)==2
        a0=[]
        for a,b in itertools.permutations([1,2,3],2):
            K=matrix(rr,cc,a,b)
            a0.append((a,b,rank(simplify(K,M)),rank(simplify(K,N))))
        assert all(min(u,v)>2 for _,_,u,v in a0)
        counts=Counter();wit=None
        for i,j in itertools.combinations(range(3),2):
            for M,N in [(I[i],I[j]),(I[j],I[i])]:
                R=span(M);C=span(mat_trans(M))
                for r in sorted(R-{0}):
                    for c in sorted(C-{0}):
                        K=[r if c>>q&1 else 0 for q in range(8)]
                        a,b=rank(simplify(K,M)),rank(simplify(K,N));counts[1,a,b]+=1
                        if a+b+1<=7:wit=(K,M,N)
                for rr,cc in itertools.product(flats(R,2),flats(C,2)):
                    for u,v in itertools.permutations([1,2,3],2):
                        K=matrix(rr,cc,u,v)
                        a,b=rank(simplify(K,M)),rank(simplify(K,N));counts[2,a,b]+=1
                        if a+b+2<=7:wit=(K,M,N)
        ans={'scheme':n,'exhaustive_rank6_candidates':a0,'rank7_direction_search_counts':{'-'.join(map(str,k)):v for k,v in sorted(counts.items())},
             'pencil_binary_rank':7 if wit else 8,'rank7_example_K_M_N':wit}
        print(n,ans['pencil_binary_rank'],ans['rank7_direction_search_counts'],flush=True)
        (D/(n+'_restricted_C_pencil_rank.json')).write_text(json.dumps(ans,indent=2)+'\n')
