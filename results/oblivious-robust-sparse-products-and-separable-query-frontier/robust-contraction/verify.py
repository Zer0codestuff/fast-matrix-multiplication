#!/usr/bin/env python3
"""Exact arithmetic controls for the fixed-query sparse contraction theorem."""
import hashlib
import functools
import itertools as it
import json
import math
import random
from fractions import Fraction as F
from collections import defaultdict

rng = random.Random(1742)
stats = defaultdict(int)
audit = hashlib.sha256()

def record(x):
    audit.update(repr(x).encode()); audit.update(b'\n')

def comps(t,d):
    if d == 1:
        yield (t,)
    else:
        for i in range(t+1):
            for tail in comps(t-i,d-1):
                yield (i,)+tail

def layers(T,d):
    return [(u,(-1)**j*math.comb(d-1,j))
            for j in range(min(T,d-1)+1) for u in comps(T-j,d)]

def kernel(a,T,terms):
    return sum(c for u,c in terms if all(i<=j for i,j in zip(u,a)))

for d in range(1,5):
    for T in range(1,8):
        terms=layers(T,d)
        for a in it.product(range(T+1),repeat=d):
            c=kernel(a,T,terms)
            subset=0
            for mask in range(1<<d):
                if sum(a[i]+1 for i in range(d) if mask>>i&1)<=T:
                    subset+=(-1)**mask.bit_count()
            assert c==subset
            # Mechanical finite difference, with only nonzero differences.
            direct=0
            for u in it.product(*[[(0,1)]+([(x+1,-1)] if x<T else []) for x in a]):
                if sum(t for t,_ in u)<=T:
                    direct+=math.prod(v for _,v in u)
            assert c==direct and abs(c)<=2**d
            assert c==0 or sum(a)+d>T
            if d==2:
                p,q=a
                expected=1 if p==q==T else -1 if p<T and q<T and p+q>=T-1 else 0
                assert c==expected
            stats['exact_prefix_patterns']+=1
            if c: stats['nonzero_prefix_patterns']+=1
        if T>=d:
            H=2**T
            for h in range(1,d+1):
                mass=0
                for a in it.product(range(T+1),repeat=h):
                    c=kernel(a+(T,)*(d-h),T,terms)
                    w=math.prod(1 if i==T else 2**(T-i-1) for i in a)
                    mass+=w*bool(c)
                assert F(mass,H**h)<=F(2**d*(T+1)**(d-1),H)
                record((d,T,h,mass,H**h))
                stats['exact_collision_probability_cases']+=1

# Small finite-seed hash and sign polynomial controls.
for b in range(1,4):
    T=2
    for x,y in it.combinations(range(1<<b),2):
        counts=[0]*(1<<(2*T))
        for seed in range(1<<(T*(b+1))):
            def hh(z):
                out=0
                for i in range(T):
                    row=(seed>>(i*(b+1)))&((1<<(b+1))-1)
                    out=2*out+((row&((1<<b)|z)).bit_count()%2)
                return out
            counts[(hh(x)<<T)|hh(y)]+=1
        assert len(set(counts))==1 and counts[0]>0
        stats['pairwise_hash_controls']+=1
for b in range(1,5):
    monos=[u for u in range(1<<b) if u.bit_count()<=3]
    assert len(monos)<=1+b+b*b+b**3
    for s in range(1,min(4,1<<b)+1):
        for labels in it.combinations(range(1<<b),s):
            rows=[sum((u&v==u)<<j for j,u in enumerate(monos)) for v in labels]
            assert all(functools.reduce(int.__xor__,
                         [rows[j] for j in range(s) if (mask>>j)&1],0)!=0
                       for mask in range(1,1<<s))
            stats['fourwise_polynomial_rank_controls']+=1

def indices(dims):
    return it.product(*[range(n) for n in dims])

def signs_all(dims):
    for bits in it.product((-1,1),repeat=sum(dims)):
        at=0; s=[]
        for n in dims: s.append(bits[at:at+n]); at+=n
        yield s

def sgn(s,i):
    return math.prod(v[j] for v,j in zip(s,i))

def prefix(h,t,T,n):
    return range(n) if 2**t>=n else tuple(x>>(T-t) for x in h)

for dims in [(2,3),(2,2,2),(2,2,2,2)]:
    inds=list(indices(dims))
    for trial in range(5):
        d=len(dims); T=2
        # Uncapped prefix patterns included in this algebra test.
        h=[[rng.randrange(2**T) for _ in range(n)] for n in dims]
        X={i:rng.randrange(-4,5) for i in inds}
        norm=sum(v*v for v in X.values())
        zz=[sum(sgn(s,i)*v for i,v in X.items()) for s in signs_all(dims)]
        assert F(sum(z*z for z in zz),len(zz))==norm
        assert F(sum(z**4 for z in zz),len(zz))<=3**d*norm**2
        stats['separable_fourth_moment_controls']+=1
        for x in inds:
            ks={}
            for y in inds:
                ks[y]=sum(c for u,c in layers(T,d)
                    if all((h[t][x[t]]>>(T-u[t]))==(h[t][y[t]]>>(T-u[t]))
                           for t in range(d)))
            assert ks[x]==1
            err=[sum(sgn(s,x)*sgn(s,y)*ks[y]*v for y,v in X.items() if y!=x)
                 for s in signs_all(dims)]
            assert sum(err)==0
            assert F(sum(e*e for e in err),len(err))==sum((ks[y]*v)**2 for y,v in X.items() if y!=x)
            stats['signed_exact_covariance_controls']+=1

def boxes(dims,k):
    V=math.prod(dims)
    if V<=k: widths=dims
    else:
        widths=[]; v=1; stop=False
        for r in dims:
            if stop: b=1
            elif v*r<=k: b=r
            else:
                b=k//v; stop=True
            widths.append(b); v*=b
        assert k<=2*v and v<=k
    grids=[[(a,min(a+b,r)) for a in range(0,r,b)] for r,b in zip(dims,widths)]
    out=list(it.product(*grids))
    assert all(math.prod(b-a for a,b in box)<=k for box in out)
    assert sum(math.prod(b-a for a,b in box) for box in out)==V
    assert len(out)<=2**(len(dims)+1)*max(F(1),F(V,k))
    return out

for d in range(1,5):
    for dims in it.product(range(1,6),repeat=d):
        for k in range(1,min(11,math.prod(dims)+1)):
            boxes(dims,k)
            stats['literal_box_partition_controls']+=1

# Standalone point-estimator bank. The decoder only receives its maps and tables.
def make_maps(dims,level,T):
    widths=[1<<max(0,(n-1).bit_length()-level) for n in dims]
    gdim=tuple((n+w-1)//w for n,w in zip(dims,widths))
    gmap=[tuple(i//w for i in range(n)) for n,w in zip(dims,widths)]
    internal=[tuple(rng.choice((-1,1)) for _ in range(n)) for n in dims]
    h=[[rng.randrange(2**T) for _ in range(g)] for g in gdim]
    sg=[tuple(rng.choice((-1,1)) for _ in range(g)) for g in gdim]
    bucket=[[prefix(hh,t,T,g) for t in range(T+1)] for hh,g in zip(h,gdim)]
    return widths,gdim,gmap,internal,sg,bucket

def maps_for(maps,u,full_noagg=False):
    widths,gdim,gmap,internal,sg,bucket=maps
    out=[]
    for i,t in enumerate(u):
        out.append(tuple((bucket[i][t][g],sg[i][g]*(1 if full_noagg else internal[i][x]))
                         for x,g in enumerate(gmap[i])))
    shape=tuple(min(g,2**t) for g,t in zip(gdim,u))
    return out,shape

def compress(X,mp):
    out=defaultdict(int)
    for i,v in X.items():
        key=tuple(m[j][0] for m,j in zip(mp,i))
        out[key]+=v*math.prod(m[j][1] for m,j in zip(mp,i))
    return {i:v for i,v in out.items() if v}

def multiply(A,B):
    by=defaultdict(list)
    for (t,j),b in B.items():
        if b: by[t].append((j,b))
    out=defaultdict(int)
    for (i,t),a in A.items():
        if a:
            for j,b in by[t]:out[i,j]+=a*b
    return {i:v for i,v in out.items() if v}

def compress_product(A,B,mp):
    aa=defaultdict(int); bb=defaultdict(int)
    for (i,t),a in A.items():
        r,s=mp[0][i]; aa[r,t]+=s*a
    for (t,j),b in B.items():
        r,s=mp[1][j]; bb[t,r]+=s*b
    return multiply(aa,bb)

def make_bank(X,dims,level,T,k,ab=None,noagg=False,check=False):
    maps=make_maps(dims,level,T)
    blocks=[]
    for u,c in layers(T,len(dims)):
        mp,shape=maps_for(maps,u,noagg)
        tab=compress_product(*ab,mp) if ab is not None else compress(X,mp)
        if check:
            assert tab==compress(X,mp)
            # Directly query actual signed restricted factors and reassemble.
            full={}
            for box in boxes(shape,k):
                restricted=tuple(tuple((r-lo,s) if lo<=r<hi else (0,0) for r,s in axis)
                                 for axis,(lo,hi) in zip(mp,box))
                got=compress_product(*ab,restricted) if ab is not None else compress(X,restricted)
                for key,v in got.items():
                    assert all(0<=j<hi-lo for j,(lo,hi) in zip(key,box))
                    key=tuple(j+lo for j,(lo,hi) in zip(key,box))
                    assert key not in full
                    full[key]=v
                stats['literal_restricted_contraction_queries']+=1
            assert full==tab
        stats['sketch_terms_built']+=1
        stats['sketch_output_volume']+=math.prod(shape)
        blocks.append((u,c,tab))
    return maps,blocks

def point(bank,i):
    maps,blocks=bank
    *_,sg,bucket=maps
    return sgn(sg,i)*sum(c*tab.get(tuple(bucket[j][t][i[j]] for j,t in enumerate(u)),0)
                    for u,c,tab in blocks)

def validate_point(bank,X,noagg=False):
    maps,blocks=bank
    widths,gdim,gmap,internal,sg,bucket=maps
    T=max(max(u) for u,_,_ in blocks)
    Y=defaultdict(int)
    for j,v in X.items():
        Y[tuple(g[jj] for g,jj in zip(gmap,j))]+=v*(1 if noagg else sgn(internal,j))
    for i in indices(gdim):
        actual=point(bank,i); expected=0
        for j,v in Y.items():
            coef=sum(c for u,c,_ in blocks if all(bucket[x][t][i[x]]==bucket[x][t][j[x]]
                                                  for x,t in enumerate(u)))
            expected+=coef*v*sgn(sg,i)*sgn(sg,j)
        assert actual==expected
        stats['literal_point_reads']+=1

for _ in range(8):
    dims=(7,9); h=4
    A={(i,t):rng.randrange(-3,4) for i in range(dims[0]) for t in range(h)}
    B={(t,j):rng.randrange(-3,4) for j in range(dims[1]) for t in range(h)}
    X=multiply(A,B)
    for lev in (2,4):
        bank=make_bank(X,dims,lev,4,3,(A,B),check=True)
        validate_point(bank,X)

# A genuinely order-three contracted output and literal absorption.
for _ in range(6):
    dims=(5,4,3); inner=3
    factors=[{(i,t):rng.randrange(-3,4) for i in range(n) for t in range(inner)} for n in dims]
    X={i:sum(math.prod(a[j,t] for a,j in zip(factors,i)) for t in range(inner)) for i in indices(dims)}
    X={i:v for i,v in X.items() if v}
    bank=make_bank(X,dims,3,4,4,check=True)
    maps,blocks=bank
    for u,c,tab in blocks:
        mp,shape=maps_for(maps,u)
        ff=[]
        for aa,m in zip(factors,mp):
            a=defaultdict(int)
            for (i,t),v in aa.items():r,s=m[i]; a[r,t]+=s*v
            ff.append(a)
        real={i:sum(math.prod(a[j,t] for a,j in zip(ff,i)) for t in range(inner)) for i in indices(shape)}
        assert {i:v for i,v in real.items() if v}==tab
        stats['literal_three_axis_factor_contractions']+=1
    validate_point(bank,X)

# Small exact end-to-end trials with reduced constants (not a probability
# certificate). All banks built before decoding. The decoder has no input X.
def decode(alllevels,leaf,dims,k,K,quantile):
    keep=[(0,)*len(dims)]
    prev=(1,)*len(dims)
    for reps in alllevels:
        gdim=reps[0][0][1]
        cand=[]
        for i in keep:
            axes=[([x] if new==old else [j for j in (2*x,2*x+1) if j<new])
                  for x,old,new in zip(i,prev,gdim)]
            for j in it.product(*axes):
                vals=sorted(abs(point(b,j)) for b in reps)
                cand.append((vals[-quantile],j))
        keep=[j for _,j in sorted(cand,key=lambda p:(-p[0],p[1]))[:K]]
        assert len(set(keep))==len(keep)
        prev=gdim
        stats['beam_candidate_scores']+=len(cand)
    out={}
    for i in keep:
        v=sorted(point(b,i) for b in leaf)[len(leaf)//2]
        if v:out[i]=v
    return out

def fixture(dims,k,X,ab=None):
    levels=max((n-1).bit_length() for n in dims)
    # Choose modest actual test widths, below the conservative theorem constants.
    T=10 if len(dims)==2 else 9
    M=65
    alllevels=[[make_bank(X,dims,l,T,k,ab) for _ in range(M)] for l in range(1,levels+1)]
    leaf=[make_bank(X,dims,levels,T,k,ab,noagg=True) for _ in range(15)]
    quantile=max(1,math.ceil(M*9/(32*3**len(dims))))
    out=decode(alllevels,leaf,dims,k,8*k,quantile)
    tail=sorted((abs(v) for v in X.values()),reverse=True)[k:]
    R2=sum(v*v for v in tail)
    err=max((abs(X.get(i,0)-out.get(i,0)) for i in indices(dims)),default=0)
    assert err*err*k<=R2, (dims,k,R2,err,tuple(sorted(out.items())))
    assert len(out)<=8*k
    record((dims,k,R2,err,tuple(sorted(out.items()))))
    stats['beam_trials']+=1
    stats['beam_nonzero_output_count']+=len(out)
    if R2==0:
        assert out==X
        stats['exact_sparse_beam_trials']+=1
    else:stats['noisy_beam_trials']+=1

# Concentrated rows/columns, signed cancellations and highly unbalanced axes.
for dims,entries in [
    ((17,19),{(2,3):500,(2,11):-113,(2,16):79,(13,3):-101}),
    ((9,27),{(0,26):-311,(0,1):111,(8,26):119,(5,26):35}),
    ((1,23),{(0,1):233,(0,17):-541}),
    ((21,1),{(2,0):91,(19,0):-73}),
]:
    h=dims[0]
    A={(i,i):1 for i in range(h)}
    B=entries.copy()
    X=multiply(A,B)
    fixture(dims,len(entries),X,(A,B))

for trial in range(4):
    dims=(17,19); n,m=dims
    # Arrow tail plus independent signed low-rank dense noise; big outputs.
    A={(2,0):1,(13,1):1,(6,2):1,(2,3):1}
    B={(0,j):(j%7)-3 for j in range(m)}
    B[0,3]=750+trial; B[0,7]=-441
    B[1,3]=-331; B[2,12]=231
    B[3,3]=-17
    for i in range(n):
        A[i,4]=((i+trial)%3)-1
    for j in range(m):
        B[4,j]=(j%3)-1
    X=multiply(A,B)
    fixture(dims,4,X,(A,B))

fixture((5,7,5),4,{(0,0,0):90,(0,1,1):-120,(0,2,1):42,(4,2,1):11})
X={i:((sum(i)%5)-2) for i in indices((5,7,5))}
X.update({(0,0,0):500,(0,1,1):-200,(0,2,1):100,(4,2,1):99})
X={i:v for i,v in X.items() if v}
fixture((5,7,5),4,X)
print(json.dumps({"controls":dict(sorted(stats.items())),"exact_evidence_sha256":audit.hexdigest()},sort_keys=True,indent=2))
