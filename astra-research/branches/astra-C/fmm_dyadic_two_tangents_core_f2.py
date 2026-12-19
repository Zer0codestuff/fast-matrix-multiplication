"""Small F2 rank scout for the universal two-tangent central core."""
import argparse,json
from itertools import product,combinations
from functools import reduce
from operator import xor
from pathlib import Path

def r1(x,y,z):
    return sum(1<<(9*i+3*j+k) for i,j,k in product(range(3),repeat=3) if (x>>i)&(y>>j)&(z>>k)&1)
def cyc(a,b,c):
    return r1(a,b,c)^r1(b,c,a)^r1(c,a,b)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    T=r1(1,1,1)^cyc(1,1,4)^cyc(2,2,4)
    terms={r1(*v):v for v in product(range(1,8),repeat=3)}
    Q={0:()}
    for n in (1,2):
        for S in combinations(terms,n):Q.setdefault(reduce(xor,S),S)
    short=[Q[x]+Q[T^x] for x in Q if (T^x) in Q]
    if short:
        Z=min(short,key=len);m=len(Z)
    else:
        Z=next((Q[T^reduce(xor,S)]+S for S in combinations(terms,3) if (T^reduce(xor,S)) in Q),None)
        m=len(Z) if Z else 6
    if Z:
        assert reduce(xor,Z)==T
    cubes={r1(v,v,v):v for v in range(1,8)}
    C=set(cubes)
    sumc={reduce(xor,S,0):S for k in range(3) for S in combinations(C,k)}
    orbits={cyc(*u):u for u in product(range(1,8),repeat=3) if len(set(u))>1}
    matches=[(u,tuple(cubes[h] for h in sumc[T^p])) for p,u in orbits.items() if T^p in sumc]
    data=dict(tensor=T,rank_if_leq5=m if Z else None,rank_lower=6 if not Z else m,
              witnessed_terms=[terms[z] for z in Z] if Z else None,cyclic_at_most5=matches)
    Path(a.out).write_text(json.dumps(data,indent=2));print(data)
