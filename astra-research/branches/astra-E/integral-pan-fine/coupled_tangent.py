#!/usr/bin/env python3
"""Exact projected tangent rank of centering-diagonal × MM2 with per-term gauges fixed."""
from itertools import product
from pathlib import Path
import sys,json,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from ternary_pan import U,V,W
from triple_koszul import reduce

def source(n):
    if n==1:return [[{j:v for j,v in enumerate(f)if v}for f in pack]for pack in zip(U,V,W)],4
    N=n-1
    D=[{i:1}for i in range(N)]+[{i:-1 for i in range(N)}]
    return [[{4*i+j:u*v for i,u in e.items()for j,v in enumerate(f)if v}
             for f in pack]for e in D for pack in zip(U,V,W)],4*N

def jac(T,d):
    for a0,F in enumerate(T):
        for a in range(3):
            b=(a+1)%3;c=(a+2)%3
            piv=min(F[a]) if a<2 else -1
            X=[(i*d**(2-b)+j*d**(2-c),u*v)for i,u in F[b].items()for j,v in F[c].items()]
            for i in range(d):
                if i==piv:continue
                q=i*d**(2-a)
                yield {(b0+q):r for b0,r in X}

def main():
    for n in list(map(int,sys.argv[1:]))or [1,3,4,8]:
        T,d=source(n)
        p=101;k=len(reduce(jac(T,d),d**3,p))
        N=len(T)*(3*d-2)
        print(json.dumps(dict(r=n,d=d,terms=len(T),gauge_fixed_variables=N,p=p,rank=k,nullity=N-k,
                                       minimum_local_deformations=9*n)),flush=True)
if __name__=='__main__':main()
