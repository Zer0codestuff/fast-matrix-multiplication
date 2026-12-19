#!/usr/bin/env python3
"""Check arbitrary-tensor companion commutants by independent row elimination."""
from itertools import product
from random import Random
import json
from slack import rr


def plain_end(W,p):
    m=len(W[0]); n=len(W[0][0]);k=n*n+m*m; equations=[]
    for A in W:
        for i,j in product(range(m),range(n)):
            e=[0]*k
            for z in range(m):e[n*n+i*m+z]=A[z][j]
            for z in range(n):e[z*n+j]=-A[i][z]
            equations.append(e)
    mat,piv=rr(equations,k,p)
    return k-len(piv)


def is_concise(W,p):
    m=len(W[0]);n=len(W[0][0])
    S=[row for A in W for row in A];T=[col for A in W for col in zip(*A)]
    return len(rr(S,n,p)[1])==n and len(rr(T,m,p)[1])==m


def tensor_unit_companion(W,a,b,c):
    m=len(W[0]);n=len(W[0][0])
    U=list(product(range(a),range(b),range(n)))
    V=list(product(range(a),range(c),range(m)))
    return [[[A[i][j] if h==g and t==w and s==v else 0
              for g,v,j in U]for h,w,i in V]
            for A,t,s in product(W,range(c),range(b))]


def run():
    data=[]
    for p in (2,3,7):
        rng=Random(p+153)
        cases=[
            ("simple", [[[1,0],[0,1]],[[0,1],[0,0]],[[0,0],[1,0]]],1),
            ("Jordan_local", [[[1,0],[0,1]],[[0,1],[0,0]]],2),
            ("field_split", [[[1,0],[0,1]],[[1,0],[0,0]]],2),
        ]
        for n,m in [(2,3),(3,2)]:
            W=[]
            while not W or not is_concise(W,p):
                W=[[[rng.randrange(p) for j in range(n)]for i in range(m)] for k in range(3)]
            cases.append((f"random_{n}_{m}",W,None))
        for name,W,expected in cases:
            assert is_concise(W,p)
            d=plain_end(W,p)
            if expected is not None:assert d==expected
            for a,b,c in [(2,1,3),(1,3,2),(2,2,2)]:
                dz=plain_end(tensor_unit_companion(W,a,b,c),p)
                assert dz==a*a*d
                data.append(dict(p=p,base=name,packet=[a,b,c],
                                 base_dimension=d,companion_dimension=dz))
    prime_full=[]
    for p in (3,5,7,11,13,17,19,23,29,31,37):
        c=next(c for c in range(2,p) if len({pow(c,j,p)for j in range(p-1)})==p-1)
        w=[pow(c,j,p)for j in range(p-1)]
        assert sum(w)==p*(p-1)//2
        prime_full.append(dict(prime=p,all_residue_widths=w,minimum_outside_dimension=sum(w)))
    return dict(companion_systems=len(data),exact_linear_systems=data,full_primitive_residue_cases=prime_full)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
