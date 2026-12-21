#!/usr/bin/env python3
"""Exact rank checks for the birth-free two-stage observer path."""
import itertools as it
import json


def rank(cols,p):
    piv={}
    for v in cols:
        v=[x%p for x in v]
        for i,a in enumerate(v):
            if not a:
                continue
            if i not in piv:
                b=pow(a,-1,p)
                piv[i]=[b*x%p for x in v]
                break
            v=[(x-a*y)%p for x,y in zip(v,piv[i])]
    return len(piv)


def test(p):
    g=3
    h={(e,j):tuple(int(i==(j+e)%g) for i in range(g))
       for e in range(6) for j in range(g)}
    cases=0; changes=0; rank_drops=0
    for bits in it.product((0,1),repeat=3):
        for cleanup in it.permutations(range(3,6)):
            # All dummy groups wrong, originals may initially differ.
            discrepancy={(e,j): (bits[e] if e<3 else 1)*(-1 if e%2 else 1)
                         for e,j in h}
            cols=lambda: [[a*discrepancy[k] for a in h[k]] for k in h]
            assert rank(cols(),p)==g
            # Some arbitrary intermediate changes during the first stage.
            for e in (0,1,1,2,0,2,2):
                for j in range(g):
                    assert rank(cols()+[h[e,j]],p)==g
                    discrepancy[e,j] = ((-1 if e%2 else 1)
                                        if discrepancy[e,j]==0 else 0)
                    assert rank(cols(),p)==g
                    changes+=1
            for e,j in h:
                if e<3:
                    discrepancy[e,j]=0
            assert rank(cols(),p)==g
            for e in cleanup:
                for j in range(g):
                    k=e,j
                    assert discrepancy[k] % p
                    old=rank(cols(),p)
                    assert rank(cols()+[h[k]],p)==old
                    discrepancy[k]=0
                    new=rank(cols(),p)
                    assert new<=old
                    rank_drops+=old-new
                    changes+=1
            assert rank(cols(),p)==0
            cases+=1
    return {'field':p,'paths':cases,'exact_rank_steps':changes,'rank_drops':rank_drops}


print(json.dumps([test(p) for p in (2,3,5)],indent=2,sort_keys=True))
