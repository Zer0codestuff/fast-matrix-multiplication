"""Exact small calculations in the V4-equivariant rank-22 obstruction."""
from itertools import combinations
from collections import Counter
import sympy as sp
from fmm_walsh_witness import D,mm,outer,add

def subsets():
    assert add(*(outer(z) for z in D))==mm()
    pairs={}
    for p in combinations(range(7),2):
        J=[i for i in range(7) if i not in p]
        ranks=[sp.Matrix([D[i][f] for i in J]).rank() for f in range(3)]
        if min(ranks)<4:pairs[p]=ranks
    assert len(pairs)==9
    A={1,2,6};B={3,4,5}
    assert set(pairs)=={tuple(sorted((a,b))) for a in A for b in B}
    for J in combinations(range(7),4):
        assert min(sp.Matrix([D[i][f] for i in J]).rank() for f in range(3))>=3
    for J in combinations(range(7),2):
        assert min(sp.Matrix([D[i][f] for i in J]).rank() for f in range(3))==2
    return pairs
if __name__=="__main__":
    for p,r in subsets().items():print(tuple(i+1 for i in p),r)
    print("exceptions form K_3,3; all 4-subsets rank >=3 and every pair independent")
