#!/usr/bin/env python3
"""Enumerate all F2 shortening templates with <=3 mixed terms under separated marginals."""
from itertools import product, permutations, combinations
from collections import Counter


def rank(words):
    p = {}
    for x in words:
        while x:
            h=x.bit_length()-1
            if h in p: x ^= p[h]
            else: p[h]=x;break
    return len(p)


def vv(x,d): return [i for i in range(d) if x>>i&1]


def atom(a,b,c,k=3):
    return sum(1<<(3*k*i+k*j+l) for i in vv(a,3) for j in vv(b,3) for l in vv(c,k))


def marginals(T,k):
    fs = [[0]* (9*k//d) for d in (3,3,k)]
    while T:
        z=T&-T;T^=z
        ij,l=divmod(z.bit_length()-1,k);i,j=divmod(ij,3)
        fs[0][j*k+l]|=1<<i
        fs[1][i*k+l]|=1<<j
        fs[2][ij]|=1<<l
    return tuple(tuple(x for x in X if x) for X in fs)


def plane(d,u): return frozenset(a for a in range(1,1<<d) if (a&u).bit_count()%2==0)


def decode2(T,U,V,W,k):
    '''Compute unique coordinates in dim <=2 marginals.'''
    basis=[]
    for F in (U,V,W):
        u=min(F);basis.append([u]+([] if len(F)==1 else [min(F-{u})]))
    ii=list(product(*[range(len(B)) for B in basis])); at=[atom(*(basis[z][a] for z,a in enumerate(j)),k) for j in ii]
    states=[0]
    for x in at: states += [s^x for s in states]
    assert len(set(states))==len(states) and T in states
    return len(basis[2]),states.index(T)


def truth_ranks_222():
    gens=set(sum(1<<(4*i+2*j+l) for i in vv(a,2) for j in vv(b,2) for l in vv(c,2)) for a,b,c in product(range(1,4),repeat=3))
    prev={0};res={0:0}
    for n in range(1,5):
        prev={x^y for x in prev for y in gens}-res.keys()
        res.update((x,n) for x in prev)
        if len(res)==256:break
    assert len(res)==256
    return res


def classify():
    R2=truth_ranks_222();print('rank2cube',sorted(Counter(R2.values()).items()))
    for k,cs in ((1,(1,1,1)),(2,(1,1,2)),(2,(1,2,3)),(3,(1,2,4))):
        T=atom(1,1,cs[0],k)^atom(2,2,cs[1],k)^atom(4,4,cs[2],k)
        for U,V in product([plane(3,t) for t in range(1,8)],repeat=2):
            X=sorted(set(range(1,8))-U);Y=sorted(set(range(1,8))-V)
            for W in [frozenset([x]) for x in range(1,1<<k)]+([plane(3,t) for t in range(1,8)] if k==3 else [frozenset((1,2,3))] if k==2 else []):
                Z=sorted(set(range(1,1<<k))-W)
                for q in range(1,min(len(X),len(Y),len(Z))+1):
                    # No gain possible for width (2,2,1) with only one singleton.
                    if q+ (2 if len(W)==1 else 3) <4:continue
                    for a,b,c in product(combinations(X,q),permutations(Y,q),permutations(Z,q)):
                        if (not q): continue
                        v=T
                        for x,y,z in zip(a,b,c):v^=atom(x,y,z,k)
                        F=marginals(v,k)
                        if not all(all(x in m for x in f) for f,m in zip(F,(U,V,W))):continue
                        if any(rank(f)!=d for f,d in zip(F,(2,2,1 if len(W)==1 else 2))):continue
                        d,s=decode2(v,U,V,W,k)
                        r=2 if d==1 else R2[s]
                        C[k,cs,q,r]+=1
                        if r+q>=4 and (k,cs,q,r) not in shown:
                            shown.add((k,cs,q,r));print('witness',k,cs,q,r,list(zip(a,b,c)),sorted(U),sorted(V),sorted(W),hex(v))
        print('finished',k,cs,[(q,r,n) for (a,b,q,r),n in sorted(C.items()) if (a,b)==(k,cs)])

if __name__=='__main__':
    C=Counter();shown=set();classify()
    print('total shortening templates in main-marginal-three cases',sum(n for (k,c,q,r),n in C.items() if q+r>=4))
