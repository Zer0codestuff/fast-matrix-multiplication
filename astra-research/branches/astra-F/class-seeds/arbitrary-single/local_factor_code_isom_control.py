#!/usr/bin/env python3
from local_factor_code_isom_replay import *
from random import Random
if __name__=='__main__':
    rng=Random(1294)
    for it in range(10):
        C=[rng.randrange(16) for _ in range(11)]
        A=[x for x in range(1,1<<11) if not xor_words(C[j] for j in bits(x))]
        B=list(system_cols(A).values())
        if len(B)!=7 or xor_words(B)==0:continue
        X=[sum(1<<i for i,x in enumerate(B) if x>>j&1) for j in range(11)]
        if not all(X):continue
        T=[(rng.randrange(1,128),rng.randrange(1,128),v) for v in X]
        M=ranks(T,[7,7,7],2)
        assert not any(m==0 for m in M[1:])
        u,t=try_map(C,M,200000)
        assert u is not None and u is not False
        print(it,'positive planted',len(u),t,flush=True)
        if it in (2,7):
            B,Q=plane_bounds(T,[7,7,7],2,11)
            u,t=try_map(C,M,200000,B)
            assert u is not None and u is not False
            print(it,'positive with all plane bounds',len(u),t,flush=True)
            if it==2:
                C3,Q3=triple_bounds(T,[7,7,7],2,11)
                u,t=try_map(C,M,200000,B,C3)
                assert u is not None and u is not False
                print(it,'positive with all 3-plane bounds',len(u),t,flush=True)
