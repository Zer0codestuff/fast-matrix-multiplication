"""Read-only, exact fixtures for finite-catalyst nonattainment."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
import json
import random


def sanitize(d,p):
    return {k:x%p if p else x for k,x in d.items() if (x%p if p else x)}


def general_source_helpers():
    rng=random.Random(222026)
    proofs=zero_laurent=survived=0
    for p,src,tgt,aux in product((0,2,3,5,7),((2,2,2),(2,3,2),(3,2,3)),
                                ((2,2,2),(3,2,2)),((2,2,3),(3,2,2))):
        S={ind:rng.randint(-3,3) for ind in product(*(range(d) for d in src))}
        M=[[[rng.randint(-2,2) for _ in range(src[i])] for _ in range(tgt[i])]
           for i in range(3)]
        P=[[[rng.randint(-2,2) for _ in range(src[i])] for _ in range(aux[i])]
           for i in range(3)]
        E=Counter()
        expect=Counter()
        F=Counter()
        G=Counter()
        for u,w in S.items():
            for e in product((0,1),repeat=3):
                power=e[0]+e[1]-2*e[2]
                for v in product(*(range(aux[i] if e[i] else tgt[i]) for i in range(3))):
                    z=w
                    for i in range(3):
                        z*= (P if e[i] else M)[i][v[i]][u[i]]
                    nodes=tuple(zip(e,v))
                    E[(power,)+nodes]+=z
                    if e in ((0,0,0),(1,1,1)):
                        expect[(0,)+nodes]+=z
                    # Maps for each helper contraction in literal target bases.
                    if e in ((0,0,1),(1,0,1)):
                        F[(v[2],v[1],e[0],v[0],power)]-=z
                    if e==(0,1,1):
                        G[(v[0],v[2],v[1],power)]-=z
        for (k,j,f,i,power),z in F.items():
            E[(power,(f,i),(0,j),(1,k))]+=z
        for (i,k,j,power),z in G.items():
            E[(power,(0,i),(1,j),(1,k))]+=z
        got=sanitize(E,p)
        assert not any(key[0]<0 for key in got)
        assert {k:v for k,v in got.items() if k[0]==0}==sanitize(expect,p)
        proofs+=1
        zero_laurent+=sum(bool(z) for z in F.values())+sum(bool(z) for z in G.values())
        survived+=sum(k[0]==0 for k in got)
    return dict(dense_resource_fixtures=proofs,negative_helper_terms=zero_laurent,
                exact_order_zero_nonzeros=survived)


def rank(a,p):
    a=[list(r) for r in a]
    j=0
    for c in range(len(a[0])):
        s=next((k for k in range(j,len(a)) if a[k][c]%p),None)
        if s is None:
            continue
        a[s],a[j]=a[j],a[s]
        u=pow(a[j][c]%p,-1,p)
        a[j]=[z*u%p for z in a[j]]
        for k in range(j+1,len(a)):
            q=a[k][c]%p
            a[k]=[(z-q*w)%p for z,w in zip(a[k],a[j])]
        j+=1
    return j


def repeated_blocks():
    total=minimum_two=0
    for p,m,n,K in product((2,3,5),(1,2,3),(1,2,3),(2,3)):
        for ticket in range(1,15):
            rng=random.Random((p*m*n*K)*100+ticket)
            X=[[rng.randrange(p) for _ in range(n)] for _ in range(m)]
            r=rank(X,p)
            # Each individual D block is scalar times I_2, so any nonzero block has rank two.
            ordinary=[[X[i][j] if q==s else 0 for j,s in product(range(n),range(2))]
                      for i,q in product(range(m),range(2))]
            T=[[ordinary[i][j] if q==s else 0 for s,j in product(range(K),range(2*n))]
               for q,i in product(range(K),range(2*m))]
            assert rank(T,p)==2*K*r
            if r:
                assert rank(T,p)>=2*K
                minimum_two+=1
            total+=1
    return dict(exact_ranks=total,nonzero_slices=minimum_two)


def returning_telescope():
    block_pairs=0
    for m in range(2,80):
        # A word is counted by the number of T-factors and diagonal factors.
        C=[(j,m-1-j) for j in range(m)]
        left=Counter((a,b+1) for a,b in C)
        right=Counter((a+1,b) for a,b in C)
        assert left-right==Counter({(0,m):1})
        assert right-left==Counter({(m,0):1})
        assert sum((left & right).values())==m-1
        block_pairs+=m-1
    return dict(witness_powers=78,exact_common_blocks=block_pairs)


def column_covers():
    cases=edges=0
    # Cover all nonzero 3-by-3 masks by the full cyclic permutation family.
    for mask in range(1,1<<9):
        P={(i,j) for i in range(3) for j in range(3) if mask>>(3*i+j)&1}
        rows=sorted({i for i,j in P})
        cover={(i,j):next(h for h in range(3) if (i,(j-h)%3) in P)
               for i,j in product(rows,range(3))}
        target=Counter(((i,),(i,j),(j,)) for i,j in product(rows,range(3)))
        out=Counter()
        for i,k in P:
            for h in range(3):
                j=(k+h)%3
                if cover[(i,j)]==h:
                    out[((i,),(i,j),(j,))]+=1
        assert out==target
        # After the crop, three columns are exactly one column times the same shared label.
        grouped=Counter(((i,),(i,0,j),(0,j)) for (i,),(_,j),_ in out)
        assert grouped==Counter(((i,),(i,0,j),(0,j)) for i,j in product(rows,range(3)))
        cases+=1
        edges+=len(out)
    return dict(masks=cases,covered_dense_edges=edges)


def root_bounds(a,q=10**14):
    lo=Fraction(isqrt((a*q*q).numerator//(a*q*q).denominator),q)
    return lo,lo+Fraction(1,q)


def numerical_ledger():
    checks=0
    for j in range(0,751):
        gamma=2+Fraction(j,3000)
        low,high=root_bounds(gamma)
        e_low,e_high=Fraction(9,4)*(2*low-gamma),Fraction(9,4)*(2*high-gamma)
        assert e_low<=Fraction(9,4)*(3-Fraction(9,4))+Fraction(1,4) and e_high>=Fraction(27,16)
        d_low=3*low-2*gamma
        d_high=3*high-2*gamma
        calc=lambda d:gamma+d+d*d/(4*gamma)
        assert calc(d_low)<=Fraction(9,4)<=calc(d_high)
        if j<750:
            assert 4*e_low>Fraction(27,4)
        checks+=1
    lo,hi=root_bounds(Fraction(2))
    tlo=Fraction(9,2)*(lo-1)
    thi=Fraction(9,2)*(hi-1)
    assert Fraction(1863961,1000000)<tlo<thi<Fraction(1863962,1000000)
    return dict(shape_ledgers=checks,ordinary_exponent_millionth_bounds=[1863961,1863962])


def main():
    out=dict(helpers=general_source_helpers(),minimum_slices=repeated_blocks(),
             exact_telescope=returning_telescope(),cover=column_covers(),exponents=numerical_ledger())
    print(json.dumps(out,sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    main()
