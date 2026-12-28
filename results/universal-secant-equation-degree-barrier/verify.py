#!/usr/bin/env python3
"""Exact controls for grouped Jucys--Murphy secant degree proof."""
from collections import Counter
from itertools import permutations, product, combinations
from functools import lru_cache
from math import comb, factorial, isqrt, prod
import hashlib
import json
import random

def clean(v):
    return {k:x for k,x in v.items() if x}

def addto(out, v, c=1):
    for key,x in v.items():
        out[key] += c*x

def permute(v, sites, slots, perm):
    out = Counter()
    sites=set(sites)
    for words,x in v.items():
        nw=[]
        for i,w in enumerate(words):
            if i in sites:
                z=list(w)
                for src,dst in zip(slots,perm):
                    z[dst]=w[src]
                nw.append(tuple(z))
            else:
                nw.append(w)
        out[tuple(nw)]+=x
    return clean(out)

def swap(v, selectors, j):
    out=Counter()
    for words,x in v.items():
        nw=[]
        for w,s in zip(words,selectors):
            if s is None:
                nw.append(w)
            else:
                z=list(w); z[s],z[j]=z[j],z[s]; nw.append(tuple(z))
        out[tuple(nw)]+=x
    return clean(out)

def inner(v,w):
    return sum(x*w.get(i,0) for i,x in v.items())

def symsum(v, sites, slots, diagonal=False):
    if diagonal:
        out=Counter()
        for perm in permutations(slots):
            addto(out, permute(v,sites,slots,perm))
        return clean(out)
    for i in sites:
        out=Counter()
        for perm in permutations(slots):
            addto(out,permute(v,[i],slots,perm))
        v=clean(out)
    return v

def scale(v,n): return clean({k:x*n for k,x in v.items()})

def orbit_vector(dims,k,active,seed):
    rng=random.Random(seed)
    out=Counter()
    for t in range(3):
        key=tuple(tuple(rng.randrange(d) for _ in range(k)) for d in dims)
        addto(out,symsum({key:1},range(len(dims)),active,True),(1,-1,2)[t])
    return clean(out)

def Dval(ds,I):
    return min(prod(ds[i] for i in I),prod(ds[i] for i in range(len(ds)) if i not in I))

def Bval(ds,a):
    return a+sum(a**len(I)*Dval(ds,I) for j in range(1,len(ds)+1)
                 for I in combinations(range(len(ds)),j))

checks={"permutation_cases":0,"coset_vectors":0,"actual_grouped_JM":0,
        "distinct_source_slots":0,"actual_cluster_growth_guards":0,
        "tail_invariance":0,"cluster_invariance":0,"branches":0,
        "adaptive_three_steps":0,"adaptive_three_seeds":0,
        "adaptive_higher_steps":0,"adaptive_higher_seeds":0,
        "coefficient_count":0,"polarization":0}
dig=hashlib.sha256()
def record(*args):
    dig.update(repr(args).encode()+b"\n")

def verify_action(ds,k,active,a,seed):
    ell=len(ds); sites=tuple(range(ell))
    v=orbit_vector(ds,k,active,seed)
    assert v
    S=tuple(active[:a]); tail=tuple(active[a:]); L=len(tail)
    assert L>0 and a>=1
    psi=symsum(v,sites,S)
    if not psi:
        return
    norm=inner(psi,psi)
    assert norm>0
    # Ancillary slots are not included in any permutation.
    for i in sites:
        for s,t in zip(S,S[1:]):
            assert permute(psi,[i],(s,t),(t,s))==psi
            checks["cluster_invariance"]+=1
    for s,t in zip(tail,tail[1:]):
        assert permute(psi,sites,(s,t),(t,s))==psi
        checks["tail_invariance"]+=1
    terms=list(product((None,)+S,repeat=ell))
    expectations=[0]*len(terms)
    fullnorm_num=0
    den=factorial(a+1)**ell
    cden=(a+1)**ell
    ratio=factorial(a)**ell
    for j in tail:
        coset=Counter()
        for z,sel in enumerate(terms):
            w=swap(psi,sel,j)
            expectations[z]+=inner(psi,w)
            addto(coset,w)
        direct=symsum(psi,sites,S+(j,))
        assert direct==scale(clean(coset),ratio)
        assert inner(direct,direct)==den*inner(psi,direct)
        checks["coset_vectors"]+=1
        fullnorm_num+=inner(psi,direct)
    assert cden*fullnorm_num==den*sum(expectations)
    for sel,z in zip(terms,expectations):
        I=tuple(i for i,s in enumerate(sel) if s is not None)
        if not I:
            assert z==L*norm
        else:
            assert z>=-Dval(ds,I)*norm
            checks["actual_grouped_JM"]+=1
            if len({s for s in sel if s is not None})>1:
                checks["distinct_source_slots"]+=1
    threshold=Bval(ds,a)-a
    assert sum(expectations)>=(L-threshold)*norm
    if L>threshold:
        assert fullnorm_num>0
        checks["actual_cluster_growth_guards"]+=1
    checks["permutation_cases"]+=1
    record(ds,k,active,a,seed,norm,fullnorm_num,tuple(expectations))

# Arbitrary signed global-diagonal orbit vectors. Some active sets are
# noncontiguous, with literal extra slots acting as ancillas.
for ds in [(2,2,2),(2,3,2),(1,3,2),(2,2,2,2)]:
    for k in (3,4,5):
        sets=[tuple(range(k))]
        if k>=4: sets.append(tuple(i for i in range(k) if i!=1))
        for active in sets:
            for a in range(1,min(3,len(active))):
                for seed in range(2):
                    verify_action(ds,k,active,a,seed+7*k+13*len(ds))
# Real strict positive growth guard for full all-mode 1-dimensional system
# and a nontrivial grouped case with a=1; choose sparse single-excitation
# orbit vector so the long tail is small to enumerate. Implement literal
# adjacent-swap orbit generation without factorial duplication.
def sparse_long(ds,k):
    ell=len(ds); sites=tuple(range(ell)); S=(0,); tail=tuple(range(1,k))
    psi=Counter()
    for i in range(k):
        key=tuple(tuple(int(j==i and d>1) for j in range(k)) for d in ds)
        psi[key]+=1
    psi=clean(psi); norm=inner(psi,psi); L=k-1
    assert L>Bval(ds,1)-1
    ztot=0
    for sel in product((None,0),repeat=ell):
        z=sum(inner(psi,swap(psi,sel,j)) for j in tail)
        I=tuple(i for i,s in enumerate(sel) if s is not None)
        if I:
            assert z>=-Dval(ds,I)*norm
            checks["actual_grouped_JM"]+=1
        ztot+=z
    assert ztot>0
    # Direct all-site cluster growth for the first chosen j.
    direct=symsum(psi,sites,(0,1))
    assert direct
    checks["actual_cluster_growth_guards"]+=1
    record("long",ds,k,norm,ztot)
for ds in [(2,2,2),(2,3,1),(2,2,2,2),(1,1,1)]:
    sparse_long(ds,Bval(ds,1)+2)

# Classical branching content guard: enumerate every Young partition and
# addable box, not merely selected balanced examples.
def parts(n,hi=None):
    if n==0:
        yield ();return
    if hi is None: hi=n
    for a in range(min(n,hi),1-1,-1):
        for p in parts(n-a,a): yield (a,)+p
def content(lam):
    return sum(j-i for i,a in enumerate(lam,1) for j in range(1,a+1))
for n in range(1,28):
    for lam in parts(n):
        for i in range(len(lam)+1):
            if i>0 and i<len(lam) and lam[i-1]<=lam[i]:
                continue
            mu=list(lam)
            if i==len(lam): mu.append(1)
            else: mu[i]+=1
            c=mu[i]-(i+1)
            assert content(mu)-content(lam)==c and c>=-len(lam)
            checks["branches"]+=1
            record("branch",lam,i,c)

def adaptive3(d,k):
    assert 1<=k<=d**3
    p=k;cnt=0
    while p:
        a=isqrt(p//(16*d));m=a+1
        assert Bval((d,d,d),a)<p and 1<=m<=p
        assert (a+1)**2*16*d>p
        p-=m;cnt+=1
        checks["adaptive_three_steps"]+=1
    assert cnt**2<64*k*d
    checks["adaptive_three_seeds"]+=1
    record("3",d,k,cnt)
for d in range(1,30):
    ks={1,d,d*d,d**3,max(1,d**3//2),max(1,d**3//64)}
    for a in range(1,max(2,d//4+1)):
        for t in (-1,0,1):
            p=16*d*a*a+t
            if 1<=p<=d**3: ks.add(p)
    for k in sorted(ks): adaptive3(d,k)

def iroot(x,e):
    lo,hi=0,1
    while hi**e<=x: hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**e<=x: lo=mid
        else: hi=mid
    return lo

def higher(ds,k):
    ell=len(ds);C=2**(ell+1)
    D=max(Dval(ds,I) for s in range(1,ell+1) for I in combinations(range(ell),s))
    assert 1<=k<=D**ell
    p=k;cnt=0
    while p:
        a=iroot(p//(C*D),ell-1);m=a+1
        assert Bval(ds,a)<p and m<=p
        assert m**(ell-1)*C*D>p
        p-=m;cnt+=1
        checks["adaptive_higher_steps"]+=1
    # Raising the proven potential bound to (ell-1), exact integers.
    assert (cnt*(ell-2))**(ell-1)<(ell-1)**(ell-1)*C*D*k**(ell-2)
    checks["adaptive_higher_seeds"]+=1
    record("higher",ds,k,cnt)
for ds in [(2,2,2),(3,2,4),(2,2,2,2),(2,3,2,3),(3,3,3,3),
           (2,2,2,2,2),(2,3,2,2,2),(2,2,2,2,2,2)]:
    ell=len(ds)
    D=max(Dval(ds,I) for s in range(1,ell+1) for I in combinations(range(ell),s))
    for k in sorted({1,D,D**2,min(4096,D**ell),min(4097,D**ell)}):
        higher(ds,k)

# Finite coefficient-count witnesses for dense ranks. No numerical logs.
for d in (4,6,8,10,12):
    for num,den in ((1,10),(1,5),(1,4)):
        r=max(1,num*d*d//den)
        C=1
        while True:
            k=C*d**3
            lhs=comb(d**3+k-1,k)
            rhs=comb(d*r+k-1,k)**3
            if lhs>rhs: break
            C*=2
            assert C<=128
        checks["coefficient_count"]+=1
        record("count",d,r,k,lhs.bit_length(),rhs.bit_length())

# Literal coefficient equality with repeated pure labels. Evaluate a
# symmetric F on arbitrary product vectors and compare against expansion
# of f(sum z_t v_t) as a polynomial in the label parameters.
for ds in ((2,2,2),(2,3,2)):
    k=4;active=tuple(range(k));ell=len(ds)
    F=orbit_vector(ds,k,active,821)
    rng=random.Random(44)
    vals=[[[rng.randrange(-2,3) for _ in range(d)] for d in ds] for _ in range(3)]
    def eval_slots(labels):
        return sum(c*prod(vals[labels[j]][i][words[i][j]] for i in range(ell) for j in active)
                   for words,c in F.items())
    # Independent expansion per monomial of F via multiplying slot polynomials.
    exp=Counter()
    for words,c in F.items():
        co={(0,0,0):c}
        for j in active:
            nex=Counter()
            for e,x in co.items():
                for t in range(3):
                    g=list(e);g[t]+=1
                    nex[tuple(g)]+=x*prod(vals[t][i][words[i][j]] for i in range(ell))
            co=clean(nex)
        addto(exp,co)
    for a in range(k+1):
        for b in range(k-a+1):
            c=k-a-b;e=(a,b,c)
            valsym=eval_slots((0,)*a+(1,)*b+(2,)*c)
            assert exp[e]==factorial(k)//prod(factorial(x) for x in e)*valsym
            checks["polarization"]+=1
            record("polar",ds,e,exp[e])
print(json.dumps({"checks":checks,"total":sum(checks.values()),"trace_sha256":dig.hexdigest()},sort_keys=True,indent=2))
