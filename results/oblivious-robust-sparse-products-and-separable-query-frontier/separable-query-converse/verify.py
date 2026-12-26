#!/usr/bin/env python3
"""Exact rank-profile and dyadic hyperbolic query controls."""
import itertools as it
import json
import math
import hashlib
from fractions import Fraction as F
from collections import defaultdict
import random

stats=defaultdict(int)
sha=hashlib.sha256()
rng=random.Random(1750)

def add(data):sha.update(repr(data).encode()+b'\n')
def comp(t,d):
    if d==1:yield (t,);return
    for a in range(t+1):
        for r in comp(t-a,d-1):yield (a,)+r

# Literal restricted rank sum and the integer version of (1). The conservative
# constants 100^d here serve only as exact controls for the finite instances.
for d in range(1,5):
    for T in range(1,8):
        K=2**T; profiles=list(comp(T,d))
        candidates=set()
        for b in range(T+1):
            for shape in comp(b,d):candidates.add(tuple(2**i for i in shape))
        for _ in range(70):
            b=rng.choice(list(comp(rng.randrange(T+1),d)))
            candidates.add(tuple(rng.randint(1,2**i) for i in b))
        for l in sorted(candidates):
            v=math.prod(l)
            assert v<=K
            mass=sum(math.prod(min(x,2**t) for x,t in zip(l,profile))
                     for profile in profiles)
            assert mass<=K*len(profiles)
            slack=max(0,(K//v).bit_length()) # floorlog(K/v)+1
            assert mass<=100**d*v*(1+slack)**(d-1)
            # Exact identity of log-integer proxy on power-of-two shapes.
            if all(x&(x-1)==0 for x in l):
                b=[x.bit_length()-1 for x in l]
                proxy=sum(F(v,2**sum(max(0,x-t) for x,t in zip(b,profile)))
                          for profile in profiles)
                assert proxy==mass
                stats['exact_power_two_deficit_identities']+=1
            stats['literal_restricted_rank_mass_controls']+=1
            add((d,T,l,mass))
def rank(A):
    if not A:return 0
    M=[[F(v) for v in r] for r in A]
    R=0
    for j in range(len(M[0])):
        i=next((i for i in range(R,len(M)) if M[i][j]),None)
        if i is None:continue
        M[R],M[i]=M[i],M[R]
        a=M[R][j]
        for i in range(R+1,len(M)):
            if (b:=M[i][j]):
                M[i]=[x-b/a*y for x,y in zip(M[i],M[R])]
        R+=1
        if R==len(M):break
    return R
for dims,k in [((3,4),2),((3,3),3),((2,2,2),2),((2,3,2),2)]:
    d=len(dims);grid=list(it.product(*[range(n) for n in dims]))
    cross=[m for m in it.product(range(2*k),repeat=d) if math.prod(i+1 for i in m)<=2*k]
    evals=[[math.prod((a+2)**u for a,u in zip(x,m)) for x in grid] for m in cross]
    for s in range(1,min(2*k,len(grid))+1):
        for S in it.combinations(range(len(grid)),s):
            assert rank([[r[i] for i in S] for r in evals])==s
            stats['exact_universal_moment_support_ranks']+=1
    U=(2*k-1).bit_length()+d
    # Cover every hyperbolic degree by a dyadic profile.
    for m in cross:
        u=[x.bit_length() for x in m] # ceil log2(m+1)
        assert sum(u)<=U
        u[0]+=U-sum(u)
        assert all(m[i]<2**u[i] for i in range(d))
        stats['dyadic_cross_coverage_controls']+=1

# Exact integer means and variances for finite sign/sparse support laws.
for dims,k in [((2,3),2),((3,3),3),((2,2,2),2)]:
    N=math.prod(dims); grid=list(it.product(*[range(n) for n in dims]))
    for trial in range(5):
        maps=[[(rng.randrange(2),rng.choice((-1,0,1))) for _ in range(n)] for n in dims]
        buckets=list(it.product(range(2),repeat=len(dims)))
        vals={b:[] for b in buckets}
        counts={b:0 for b in buckets}
        for j in grid:
            x=[maps[i][t] for i,t in enumerate(j)]
            key=tuple(a for a,s in x); sign=math.prod(s for a,s in x)
            counts[key]+=bool(sign)
        for supp in it.combinations(grid,k):
            for signs in it.product((-1,1),repeat=k):
                out={b:0 for b in buckets}
                for j,v in zip(supp,signs):
                    x=[maps[i][t] for i,t in enumerate(j)]
                    key=tuple(a for a,s in x); sign=math.prod(s for a,s in x)
                    out[key]+=sign*v
                for b in buckets:vals[b].append(out[b])
        for b in buckets:
            assert sum(vals[b])==0
            assert F(sum(v*v for v in vals[b]),len(vals[b]))==F(k*counts[b],N)
            stats['literal_signed_preimage_variance_controls']+=1
        assert sum(counts.values())<=N
print(json.dumps({'controls':dict(sorted(stats.items())),'exact_evidence_sha256':sha.hexdigest()},sort_keys=True,indent=2))
