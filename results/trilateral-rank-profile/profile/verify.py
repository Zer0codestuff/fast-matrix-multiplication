#!/usr/bin/env python3
"""Exact support, degree, coefficient and conditional word checks."""
from itertools import combinations_with_replacement, product
from collections import Counter, defaultdict
from math import isqrt, prod, comb
import json
import random

def box(i,l):
    if i<=l:return None
    v=(i^l).bit_length()-1
    base=i>>(v+1)<<(v+1);m=base+(1<<v)
    p=(i-m+1).bit_length()-1
    q=(m-l).bit_length()-1
    return v,base,p,q

def hmin(b):return (1<<b[2])+(1<<b[3])-1
def color(b):return (b[0],b[2],b[3])

def partition():
    counts=Counter()
    for z in range(1,66):
        frac=defaultdict(set)
        colors=defaultdict(list)
        for i,l in product(range(z+1),repeat=2):
            b=box(i,l)
            if b is not None:frac[b].add((i,l))
        for b,S in frac.items():
            I={i for i,l in S};L={l for i,l in S}
            assert S==set(product(I,L))
            assert max(i-l for i,l in S)<=2*hmin(b)
            assert min(i-l for i,l in S)>=hmin(b)
            colors[color(b)].append((I,L))
        assert sum(map(len,frac.values()))==z*(z+1)//2
        for cs in colors.values():
            for j,(I,L) in enumerate(cs):
                for II,LL in cs[j+1:]:
                    assert not I&II and not L&LL
                    counts['same_color_disjointness']+=1
        counts['positive_pairs']+=sum(map(len,frac.values()))
        counts['boxes']+=len(frac)
    return counts

def zero_table(n,m,z):
    # Key: exact YZ and XZ counts, interpreted as B and C.
    closed={}
    for X in combinations_with_replacement(range(z+1),n):
        for Y in combinations_with_replacement(range(z+1),m):
            k=(sum(Y),sum(X))
            c=sum(i+j<=z for i,j in product(X,Y))
            closed[k]=max(closed.get(k,0),c)
    brute={}
    sources=[list(product(range(a),range(b))) for a,b in ((n,m),(m,z),(n,z))]
    bounds=list(map(len,sources)); size=sum(bounds)
    for mask in range(1<<size):
        bank=[];v=mask
        for P,L in zip(sources,bounds):
            bank.append({w for i,w in enumerate(P) if v>>i&1})
            v>>=L
        E,F,G=bank;k=(len(F),len(G))
        if len(E)<=brute.get(k,-1):continue
        if any((i,j) in E and (j,k) in F and (i,k) in G
               for i,j,k in product(range(n),range(m),range(z))):
            continue
        brute[k]=len(E)
    assert closed==brute
    return [size,1<<size,len(closed)]

def rounded_crop(s,t,k):
    m=isqrt(k-1)+1
    if m<=min(s,t):
        a,b=m,m
        assert k<=(a*b)<4*k if k>1 else a*b==1
    elif s<t:
        a,b=s,(k+s-1)//s
    else:
        a,b=(k+t-1)//t,t
    assert a<=s and b<=t and a*b>=k
    return a,b

def integral_witnesses():
    rng=random.Random(72133)
    stats=Counter()
    for rep in range(64):
        x,y,z=(rng.randint(3,k) for k in (11,13,23))
        U=[rng.randint(0,z) for _ in range(x)]
        V=[rng.randint(0,z) for _ in range(y)]
        G={(i,t) for i in range(x) for t in range(U[i])}
        F={(j,t) for j in range(y) for t in range(z-V[j],z)}
        assert len(G)==sum(U) and len(F)==sum(V)
        cells=defaultdict(list);off=[]
        for i,j in product(range(x),range(y)):
            B=box(U[i],z-V[j])
            (cells[B] if B is not None else off).append((i,j))
        rng.shuffle(off)
        E=set(off[:rng.randint(0,len(off))]);coeff={}
        for B,pairs in cells.items():
            I=sorted({i for i,j in pairs});J=sorted({j for i,j in pairs})
            assert set(pairs)==set(product(I,J))
            k=rng.randint(0,len(pairs))
            if not k: continue
            a,b=rounded_crop(len(I),len(J),k)
            active=set(list(product(I[:a],J[:b]))[:k])
            assert not E&active
            E.update(active)
            Z=range(z-max(V[j] for j in J),max(U[i] for i in I))
            assert hmin(B)<=len(Z)<=2*hmin(B)
            for i,j,t in product(I[:a],J[:b],Z):
                if (i,j) in active and (i,t) in G and (j,t) in F:
                    coeff[i,j,t]=coeff.get((i,j,t),0)+1
            stats['nonempty_crops']+=1
        target={(i,j,t) for i,j,t in product(range(x),range(y),range(z))
                if (i,j) in E and (i,t) in G and (j,t) in F}
        assert set(coeff)==target and all(v==1 for v in coeff.values())
        stats['witnesses']+=1
        # Every off-trace coefficient is zero by explicit physical support.
        stats['brent_positions_including_zeros_by_support']+=x*x*y*y*z*z
        stats['nonzero_coefficients']+=len(target)
    return stats

def pull(word,perm):return tuple(word[i] for i in perm)
def match_perm(S,T):
    banks=defaultdict(list)
    for i,c in enumerate(S):banks[c].append(i)
    out=tuple(banks[c].pop() for c in T)
    assert not any(banks.values())
    assert pull(S,out)==tuple(T)
    return out

def conditional_types():
    L=8;W=list(product((0,1),repeat=L));x0=(0,)*4+(1,)*4
    y0=(0,0,1,1)*2
    def weight(x,y,z):
        return prod(((-1 if (i+j+k)%2 else 1)*(1+4*i+2*j+k))
                    for i,j,k in zip(x,y,z))
    X=[t for t in W if sum(t)==4]
    Y=[t for t in W if sum(t[:4])==sum(t[4:])==2]
    Z=[t for t in W if set(Counter(zip(x0,y0,t)).values())=={1}
       and len(set(zip(x0,y0,t)))==8]
    assert (len(X),len(Y),len(Z))==(comb(8,4),comb(4,2)**2,2**4)
    assert len(X)*len(Y)*len(Z)==40320
    assert len({(x,y) for x in X for y in W})==len(X)*len(W)
    assert len({(x,z) for x in X for z in W})==len(X)*len(W)
    assert len({(y,z) for y in Y for z in W})==len(Y)*len(W)
    checks=0
    for x in X:
        p=match_perm(x0,x)
        for y,z in product(Y[:3],Z):
            a=weight(x0,y,z);b=weight(x,pull(y,p),pull(z,p))
            assert a==b; checks+=1
    for y in Y:
        target=list(zip(x0,y))
        p=match_perm(list(zip(x0,y0)),target)
        assert pull(x0,p)==x0
        for z in Z:
            assert weight(x0,y0,z)==weight(x0,y,pull(z,p))
            checks+=1
    even=[(x,y,z) for x,y,z in product((0,1),repeat=3) if (x+y+z)%2==0]
    odd=[(x,y,z) for x,y,z in product((0,1),repeat=3) if (x+y+z)%2==1]
    for i,j in ((0,1),(1,2),(2,0)):
        assert Counter((w[i],w[j]) for w in even)==Counter((w[i],w[j]) for w in odd)
    assert set(even).isdisjoint(odd)
    return {'lengths':[len(X),len(Y),len(Z)],'weighted_isomorphism_checks':checks,
            'joint_type_not_determined_by_pair_projections':True}

print(json.dumps({'dyadic_partition':partition(),
                  'zero_census':[zero_table(*d) for d in ((1,2,3),(2,2,2),(2,2,3))],
                  'coefficient_replay':integral_witnesses(),
                  'conditional_types':conditional_types()},indent=2,sort_keys=True))
