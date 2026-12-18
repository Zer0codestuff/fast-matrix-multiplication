#!/usr/bin/env python3
'''Examine all 256 core tensors inside the three 2D native defect spaces of the hard old-five diagonal block.''' 
from residual_local_pencil_exact_slack1 import pencil,test,test_slack2,unfold
from residual_structure import rank,xor_words
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import sys,json,time
D=Path(__file__).resolve().parent

def main():
    n='4x4x4_48_201';J=json.loads((D/(n+'_release5_hard_embedding.json')).read_text());G=J['outer_factors'];IX=J['released']
    pairs=[[1<<i|1<<j for i,j in combinations(range(5),2) if G[i][m]>>8==G[j][m]>>8] for m in range(3)]
    assert all(len(z)==rank(z)==2 for z in pairs)
    W=[[0,*z,z[0]^z[1]] for z in pairs]
    def pure(t):
        a,b,c=t
        return sum(((a>>i&1)*(b>>j&1)*(c>>k&1))<<(4*i+2*j+k) for i,j,k in product(range(2),repeat=3))
    D0={pure(t):[t] for t in product(range(1,4),repeat=3)};D1={0:[]};D1.update(D0)
    for r in range(2,5):
        nxt={a^b:v+w for a,v in D1.items() for b,w in D0.items() if a^b not in D1};D1.update(nxt)
        if len(D1)==256:break
    assert len(D1)==256
    stats=Counter();bad=[];U=[];by=[]
    std=[(1<<j,1<<j,1<<j) for j in range(5)]
    def ev(A):return [xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in A) for i,j,k in product(range(5),repeat=3)]
    for H,terms in sorted(D1.items()):
        r=len(terms)
        if not r:continue
        assert r<=3
        S=[tuple(W[i][t[i]] for i in range(3)) for t in terms]
        X=std+S
        P,a,b=pencil(*zip(*X));u=4+r
        assert a==b==rank(P)==5
        f,W0=test(P,a,b,u) if u<=6 else test_slack2(P,a,b)
        stats[r,f]+=1
        if W0:
            T=unfold(P,W0,a,b);assert ev(T)==ev(X)
            print('non-additive in defect block',H,'rankH',r,'rank upper',len(T),'new factors',T,flush=True)
            U.append([H,r,T,terms])
        elif not f.startswith('no '):bad.append((H,r,terms,f))
    print('released',IX,'native defect pairs',pairs,'stats',sorted(stats.items()),'explicit nonadditives',len(U),'unresolved',len(bad),flush=True)
    (D/(n+'_release5_defect_cube.json')).write_text(json.dumps({'released':IX,'pairs':pairs,'rank_distribution':dict(Counter(len(T) for T in D1.values())),'tested':list(stats.items()),'nonadditive':U,'unresolved':bad},separators=(',',':'))+'\n')
if __name__=='__main__':main()
