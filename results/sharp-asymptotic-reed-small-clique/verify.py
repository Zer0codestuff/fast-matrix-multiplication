#!/usr/bin/env python3
"""Exact finite checks of the physical exchange and conditional-counting identities.
Not a finite verification of the asymptotic theorem; all large constants are symbolic.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from math import isqrt
import random

C=Counter()

def bits(mask):
    while mask:
        l=mask & -mask
        yield l.bit_length()-1
        mask ^= l

def subsets(mask):
    s=mask
    while True:
        yield s
        if not s: break
        s=(s-1)&mask

def clique(mask,A):
    return all(not ((mask ^ (1<<i)) & ~A[i]) for i in bits(mask))

def proper(state,A):
    return all(not state[i] or all(state[j]!=state[i] for j in bits(A[i])) for i in range(len(A)))

def states(A,k):
    n=len(A)
    v=[0]*n
    def dfs(i):
        if i==n:
            yield tuple(v)
            return
        excluded={v[j] for j in bits(A[i] & ((1<<i)-1))}
        for c in range(k+1):
            if c==0 or c not in excluded:
                v[i]=c
                yield from dfs(i+1)
        v[i]=0
    return dfs(0)

def banks(s,A,k):
    n=len(A)
    m=[0]*(k+1)
    for i,c in enumerate(s): m[c]|=1<<i
    P=[0]*n
    for h in range(n):
        for c in range(1,k+1):
            b=A[h]&m[c]
            if b and not b&(b-1):
                P[b.bit_length()-1] |= 1<<h
    return m,P

def apply(s, changes,A,expected):
    a=list(s)
    for i,c in changes: a[i]=c
    a=tuple(a)
    assert proper(a,A)
    assert sum(c!=0 for c in a)==expected
    return a

def gain_checks(s,A,k, P,m,full=False):
    """Literal improving recolorings whenever a claimed clique structure fails."""
    n=len(s)
    cnt=n-m[0].bit_count()
    R=[p&m[0] for p in P]
    for y in range(n):
        for h,hp in combinations(bits(R[y]),2):
            if not (A[h]>>hp)&1:
                apply(s,[(y,0),(h,s[y]),(hp,s[y])],A,cnt+1)
                C["actual_single_donor_gain"]+=1
                if not full: break
    for x in range(n):
        if not s[x]: continue
        S=[y for y in bits(P[x]) if s[y] and R[y].bit_count()>=2]
        for y,z in combinations(S,2):
            if s[y]!=s[z] and not ((A[y]>>z)&1):
                h,hp=next((i,j) for i in bits(R[y]) for j in bits(R[z]) if i!=j)
                apply(s,[(y,0),(z,0),(h,s[y]),(hp,s[z])],A,cnt)
                apply(s,[(x,0),(y,s[x]),(z,s[x]),(h,s[y]),(hp,s[z])],A,cnt+1)
                C["actual_cross_color_gain"]+=1
            if s[y]==s[z]:
                assert not R[y]&R[z]
                for h,hp in product(bits(R[y]),bits(R[z])):
                    if not ((A[h]>>hp)&1):
                        apply(s,[(y,0),(z,0),(h,s[y]),(hp,s[z])],A,cnt)
                        apply(s,[(x,0),(y,s[x]),(z,s[x]),(h,s[y]),(hp,s[z])],A,cnt+1)
                        C["actual_same_color_gain"]+=1
                        if not full: break

def examine(A,k,rng):
    n=len(A); D=max(x.bit_count() for x in A)
    w=max(s.bit_count() for s in range(1<<n) if clique(s,A))
    delta=max(0,2*k-D)
    ball3=[]
    for z in range(n):
        b=1<<z
        for _ in range(3):
            for i in list(bits(b)): b|=A[i]
        ball3.append(b)
    B=[0]*n
    pop=lambda s:sum(c!=0 for c in s)
    mx=-1; cs=[]
    for s in states(A,k):
        C["actual_proper_partial_colorings"]+=1
        p=pop(s)
        if p>mx: cs=[]; mx=p
        if p==mx: cs.append(s)
        if rng.randrange(20)==0:
            m,P=banks(s,A,k)
            gain_checks(s,A,k,P,m)
    ss=set(cs)
    cache={s:banks(s,A,k) for s in cs}
    allw=set()
    byW=defaultdict(list)
    for s in cs:
        m,P=cache[s]
        for W in subsets(m[0]):
            allw.add(W)
            byW[W].append(s)
    C["graph_palette_pairs"]+=1
    C["maximum_partial_colorings"]+=len(cs)
    C["nonempty_forced_families"]+=len(allw)
    for W in sorted(allw):
        family=byW[W]
        moment=defaultdict(int)
        # When fixed condition set I is nonempty, use singleton artificial tau.
        # This checks the exact transfer bijections and distance locality even at
        # tiny tau, where the actual probability estimates are not assumed.
        conditioned_n=Counter()
        f1=Counter(); rev1=Counter()
        f2=Counter(); rev2=Counter()
        for s in family:
            m,P=cache[s]
            free=m[0]&~W
            R=[p&free for p in P]
            H=[(a&free).bit_count() for a in A]
            c=[r.bit_count() for r in R]
            for h in bits(m[0]):
                assert all(A[h]&m[j] for j in range(1,k+1))
                donors=[y for y in bits(A[h]) if (P[y]>>h)&1]
                assert len(donors)>=delta
                C["blank_all_colors_and_unique_donors"]+=1
            for y in range(n):
                assert clique(R[y],A)
                C["recipient_cliques"]+=1
            for x in range(n):
                if not s[x]: continue
                a=s[x]; cl=m[a]
                S=[y for y in bits(P[x]) if s[y] and c[y]>=2]
                for y,z in combinations(S,2):
                    if s[y]!=s[z]:
                        assert (A[y]>>z)&1
                        C["cross_color_donor_edges"]+=1
                U=0
                bycolor=defaultdict(int)
                for y in S:
                    assert not bycolor[s[y]]&R[y]
                    bycolor[s[y]] |= R[y]
                for r in bycolor.values():
                    assert clique(r,A) and r.bit_count()<=w
                    U+=r.bit_count()
                    C["same_color_physical_union_cliques"]+=1
                for y in bits(P[x]):
                    if s[y] and c[y]==1: U+=1
                assert U==sum(c[y] for y in bits(P[x]) if s[y])
                assert len(bycolor)<=w and U<=w*w+D
                C["two_level_reverse_bounds"]+=1
                # Every actual reverse move from colored neighbor y in P_x.
                for h in bits(P[x]):
                    if not s[h]: continue
                    assert s[h]!=a
                    for y in bits(R[h]):
                        inv=apply(s,[(h,0),(y,s[h])],A,mx)
                        assert inv in ss and not W & ~(cache[inv][0][0])
                        im,ip=cache[inv]
                        assert inv[x]==a and im[a]==cl and (ip[x]>>h)&1 and (ip[y]>>h)&1
                        key=(x,a,cl)
                        rev1[key]+=1
                        for b in range(n):
                            ih=(A[b]&im[0]&~W).bit_count()
                            for tau in (1,2,3):
                                if H[b]<tau and ih<tau: rev1[key+(b,tau)]+=1
                        C["actual_class_reverse_transfers"]+=1
            for h in bits(free):
                donors=[y for y in bits(A[h]) if (P[y]>>h)&1]
                for y in donors:
                    v=apply(s,[(h,s[y]),(y,0)],A,mx)
                    assert v in ss
                    vm,vP=cache[v]
                    assert not W & ~vm[0] and (vP[h]>>y)&1
                    VH=[(a&vm[0]&~W).bit_count() for a in A]
                    assert all(abs(q-r)<=1 for q,r in zip(H,VH))
                    C["actual_forward_transfers"]+=1
                    for z in bits(A[h]):
                        f2[z]+=1
                        for b in range(n):
                            if not ((ball3[z]>>b)&1): assert H[b]==VH[b]
                            for tau in (1,2,3):
                                if H[b]<tau and VH[b]<tau: f2[(z,b,tau)]+=1
                        C["physical_neighborhood_forward"]+=1
                    for x in donors:
                        if x==y: continue
                        assert s[x]!=s[y] and vm[s[x]]==m[s[x]] and (vP[x]>>h)&1
                        key=(x,s[x],m[s[x]])
                        f1[key]+=1
                        for b in range(n):
                            for tau in (1,2,3):
                                if H[b]<tau and VH[b]<tau:
                                    f1[key+(b,tau)]+=1
                                elif H[b]<tau<=VH[b]:
                                    assert H[b]==tau-1 and VH[b]==tau and (A[b]>>y)&1 and (ball3[x]>>b)&1
                                    C["actual_condition_boundary_crossings"]+=1
                        C["physical_class_forward"]+=1
            for h in range(n):
                for y in bits(R[h]):
                    inv=apply(s,[(h,0),(y,s[h])],A,mx)
                    assert inv in ss
                    im,_=cache[inv]
                    for z in bits(A[h]):
                        rev2[z]+=1
                        for b in range(n):
                            ih=(A[b]&im[0]&~W).bit_count()
                            for tau in (1,2,3):
                                if H[b]<tau and ih<tau: rev2[(z,b,tau)]+=1
                        C["physical_neighborhood_reverse"]+=1
            for z in range(n):
                fallen=1
                for r in range(H[z]+1):
                    if r: fallen*=H[z]-r+1
                    moment[(z,-1,0,r)]+=fallen
                    for b in range(n):
                        if (ball3[z]>>b)&1: continue
                        for tau in (1,2,3):
                            if H[b]<tau: moment[(z,b,tau,r)]+=fallen
        assert f1==rev1 and f2==rev2
        C["matching_class_transfer_bijection_cells"]+=len(f1)
        C["matching_neighborhood_transfer_bijection_cells"]+=len(f2)
        # Exact sequentially forced factorial moment recurrence.  The family
        # after W enlargement is computed from all global maxima, not by a
        # fresh maximum among colorings with W blank.
        for z in range(n):
            choices=[(-1,0)]+[(b,tau) for b in range(n) if not ((ball3[z]>>b)&1) for tau in (1,2,3)]
            for b,tau in choices:
                for r in range(1,A[z].bit_count()+2):
                    total=0
                    for h in bits(A[z]&~W):
                        nw=W|(1<<h)
                        for s in byW.get(nw,()):
                            m,_=cache[s]
                            f=m[0]&~nw
                            if b>=0 and (A[b]&f).bit_count()>=tau: continue
                            a=(A[z]&f).bit_count()
                            part=1
                            for q in range(r-1):
                                part*=max(0,a-q)
                            total+=part
                    assert moment.get((z,b,tau,r),0)==total
                    C["actual_far_forced_factorial_moment_cells"]+=1

def from_mask(n,b):
    A=[0]*n
    for i,j in combinations(range(n),2):
        if b&1: A[i]|=1<<j; A[j]|=1<<i
        b>>=1
    return A

def ceilroot3(x):
    lo,hi=0,1
    while hi**3<x: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3>=x: hi=m
        else: lo=m
    return hi

def param():
    assert 64*32**8 <=61**8
    for D in range(1,5001):
        ws=range(1,D+2) if D<=100 else sorted({1,2,isqrt(D),max(1,D//10),D//2,D,D+1})
        for w in ws:
            U=w*w+D
            cr=ceilroot3(D*U)
            assert (cr-1)**3<D*U<=cr**3
            log2ceil=(D+1).bit_length()
            assert 2**(log2ceil-1)<D+2<=2**log2ceil
            t=max(4*cr,16*log2ceil,8)
            assert t**3>=64*D*U and 8*D**4<=(1<<t) and 8*D**3<=(1<<t)
            k=(D+1)//2+t
            if (D+1)//2+2*t<D+1:
                assert k<=D and 2*k-D>=2*t and k+t<D+1
            C["exact_parameter_integer_guards"]+=1

def main():
    rng=random.Random(30122026)
    for n in range(1,6):
        for m in range(1<<(n*(n-1)//2)):
            A=from_mask(n,m)
            C["distinct_graphs_examined"]+=1
            for k in range(1,min(3,n)+1):
                examine(A,k,rng)
    for n,number in ((6,48),(7,32),(8,12)):
        N=1<<(n*(n-1)//2)
        ms=sorted(set([0,N-1]+[rng.randrange(N) for _ in range(number)]))
        for m in ms:
            A=from_mask(n,m)
            C["distinct_graphs_examined"]+=1
            for k in (1,2,3):
                examine(A,k,rng)
    # Force explicit violations with physically realized improving exchanges.
    # x=0, beta donors=1,2, their two distinct free recipients each =3..6.
    for distinct in (False,True):
        n=7
        es=[(0,1),(0,2),(1,3),(1,4),(2,5),(2,6)]
        A=[0]*n
        for i,j in es: A[i]|=1<<j; A[j]|=1<<i
        s=(1,2,3 if distinct else 2,0,0,0,0)
        m,P=banks(s,A,3)
        gain_checks(s,A,3,P,m,True)
    param()
    assert C["actual_same_color_gain"] and C["actual_cross_color_gain"] and C["actual_single_donor_gain"]
    print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))

if __name__=="__main__": main()
