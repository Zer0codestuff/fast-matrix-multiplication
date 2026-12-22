"""Exact ordered replay of an arbitrary permutation-lift bank transfer."""
from itertools import product,combinations
from random import Random
from collections import Counter
from pathlib import Path
import json
from replay_rr_product_palette import zadd,zscale,zmul

def go(H,S,D,F0,seed):
    R=Random(seed);tu=list(product(range(2),repeat=H));tg=list(product(range(2),repeat=S))
    def px(a,x):return tuple(F0(a,x))
    def xor(a,b):return tuple(x^y for x,y in zip(a,b,strict=True))
    def mat():return tuple(R.randrange(-3,4) for _ in range(4))
    tags=list(range(D))
    M=[]
    for t,b in product(tu,tg):
        ls=[]
        for a in tu:
            x=xor(a,t);y=xor(b,px(a,x));ls.append(((a,b),(x,y)))
        assert len({i for i,j in ls})==len(ls)==len({j for i,j in ls})
        M.append(ls)
    base={e for ls in M for e in ls}
    assert len(base)==sum(map(len,M))
    chart={}
    for e in sorted(base):
        C=tags[:];R.shuffle(C);chart[e]=C
    assert len({tuple(x) for x in chart.values()})>1
    assert any(v!=i for X in chart.values() for i,v in enumerate(X))
    ll=sorted({(i,c) for i,j in base for c in tags});rr=sorted({(j,c) for i,j in base for c in tags})
    A={i:(mat(),mat()) for i in ll};B={j:(mat(),mat()) for j in rr}
    true={((i,c),(j,chart[i,j][c])) for i,j in base for c in tags}
    assert len(true)==D*len(base)
    # Construct base literal bank independently of permutations, then saturate.
    Ebank=set()
    for ls in M:
        for i,j in ls:
            for i1,j1 in ls:
                if i==i1:continue
                Ebank.update([(i,j1,0,0),(i,j1,1,0),(i1,j,0,0),(i1,j,0,1)])
    bank={((i,c),(j,f),r,s):zmul(A[i,c][r],B[j,f][s])
          for (i,j,r,s) in Ebank for c,f in product(tags,repeat=2)}
    assert len(bank)==D**2*len(Ebank)
    seen=set();used=Counter();count=Counter();Dpriv=0
    for ls in M:
        for tag in tags:
            ups=[((i,tag),(j,chart[i,j][tag])) for i,j in ls]
            assert len({i for i,j in ups})==len({j for i,j in ups})==len(ups)
            P=zadd(*(A[i][0] for i,j in ups));Q=zadd(*(B[j][0] for i,j in ups))
            full=zmul(P,Q);Dpriv+=1
            for i,j in ups:
                assert (i,j) not in seen;seen.add((i,j))
                priv=zmul(zadd(P,zscale(-1,A[i][0]),A[i][1]),
                          zadd(Q,zscale(-1,B[j][0]),zscale(-1,B[j][1])));Dpriv+=1
                corr=[]
                live=[x for x in ups if x[0]!=i]
                for i1,j1 in live:
                    for (aa,bb,r,s,sign) in [(i,j1,0,0,1),(i,j1,1,0,-1),
                                               (i1,j,0,0,1),(i1,j,0,1,1)]:
                        key=(aa,bb,r,s);used[key]+=1;corr.append(zscale(-sign,bank[key]))
                        bp=(aa[0],bb[0])
                        if bp in base and (aa,bb) not in true:count['cross_uses_base_edge_but_off_lift']+=1
                        if bp not in base:count['cross_uses_off_base']+=1
                assert zadd(full,zscale(-1,priv),*corr)==zadd(zmul(A[i][0],B[j][0]),zmul(A[i][1],B[j][1]))
    assert seen==true
    assert count['cross_uses_base_edge_but_off_lift']>0
    def biclique_counts(edges,vertices,t):
        nei={i:set() for i in vertices}
        for i,j in edges:nei[i].add(j)
        ans=0
        for seq in combinations(vertices,t):
            common=set.intersection(*(nei[i] for i in seq))
            if len(common)>=t:
                from math import comb
                ans+=comb(len(common),t)
        return ans
    t=3
    return dict(H=H,S=S,D=D,base_edges=len(base),lift_edges=len(true),
                independent_edge_permutation_values=len({tuple(x) for x in chart.values()}),
                base_K33=biclique_counts(base,sorted({i for i,j in base}),t),
                lifted_K33=biclique_counts(true,ll,t),
                base_bank_keys=len(Ebank),saturated_lift_bank_keys=len(bank),used_lift_bank_keys=len(used),
                exact_ordered_M2Z_outputs=len(seen),private_products=Dpriv,**count)

def bits(a,x):return tuple(a[i]&x[i] for i in range(len(a)))
def diag_sum(a,x):return (sum(bits(a,x))&1,)

if __name__=="__main__":
    r=[
        go(2,1,4,diag_sum,112),
        go(3,1,5,diag_sum,919),
        go(2,1,5,lambda a,x:(0,),315), # base complete rectangles
        go(2,2,4,bits,330),
    ]
    print(r)
    (Path(__file__).parent/'RR-PERMUTATION-LIFT-MASK-TRANSFER-REPLAY.json').write_text(json.dumps(r,indent=2)+'\n')
