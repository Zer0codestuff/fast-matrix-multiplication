#!/usr/bin/env python3
"""Independent full-space span regression for the outer-cut certificate."""
from local_outer_mod4_obstruction import *

def full_test(S,R,J):
    IX=set(bits(J));U=[list(system_cols(S[i][m] for i in IX).values()) for m in range(3)]
    def within():
        for m in range(3):
            a,b=(m+1)%3,(m+2)%3
            for v,w in product(U[a],U[b]):
                X=[0]*3;X[a]=v;X[b]=w
                for j in range(16):
                    X[m]=1<<j;yield rank1(*X,shape)
    E=system_cols(v for T in (jacobian([t for i,t in enumerate(S) if i not in IX],shape),within()) for v in T)
    return member(E,R)
if __name__=='__main__':
    S=read('AT47');R=residual(S,shape,goal)
    J=[int(l.split()[0]) for l in (H/'deep_removals_AT47_n9_postcodim1_masks.txt').read_text().splitlines()]
    rng=Random(25482);Q=Counter()
    for k in rng.sample(J,40):
        r,_,_=one(S,R,k,{})
        assert r==full_test(S,R,k)
        Q[r]+=1
    print(dict(Q),'all 40 exact full-span checks agree',flush=True)
