"""Finite exact rank of the residual core for three polar cyclic cubes."""
import argparse,json
from itertools import product,combinations
from functools import reduce
from operator import xor
from pathlib import Path
from fmm_dyadic_two_tangents_core_f2 import r1,cyc

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    terms={r1(*v):v for v in product(range(1,8),repeat=3)};D={0:()}
    for n in (1,2):
        for L in combinations(terms,n):D.setdefault(reduce(xor,L),L)
    O=[]
    for d in (0,1):
        T=cyc(1,1,4)^cyc(2,2,1)^(r1(1,1,1) if d else 0)
        assert not any(T^k in D for k in D)
        W=next((D[T^reduce(xor,a)]+a for a in combinations(terms,3) if T^reduce(xor,a) in D))
        assert len(W)==5 and reduce(xor,W)==T
        w=4^2^((d^1)*1)
        V=cyc(1,1,w)^r1(2,2,2)^r1(3,3,3)
        assert V==T
        O.append(dict(d=d,T=T,rank=5,ordinary_5=[terms[v] for v in W],cyclic_5=dict(orbit=(1,1,w),cubes=[2,3]),
                      distinct_two_term_sums=len(D)))
    Path(a.out).write_text(json.dumps(O,indent=2));print(O)
