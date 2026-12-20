#!/usr/bin/env python3
"""Exact compact replay of the rank guards and the full signed anchor identity."""
from collections import Counter
from itertools import permutations, product
from math import isqrt
import hashlib
import json
from two_flip_fixture import NCL, expand


def rank(rows, p):
    E={}
    for r in rows:
        x={k:v%p for k,v in r.items() if v%p}
        while x:
            j=min(x)
            if j not in E:
                inv=pow(x[j],-1,p)
                E[j]={k:v*inv%p for k,v in x.items()};break
            c=x[j]
            for k,v in E[j].items():
                s=(x.get(k,0)-c*v)%p
                if s:x[k]=s
                else:x.pop(k,None)
    return len(E)

def mat_rank(s, n, p):
    D={}
    for q in s:
        i,j=divmod(q,n)
        D.setdefault(i,{})[j]=1
    return rank(list(D.values()),p)

def signed_rigid_guards(n):
    # Use the projective all-field version (2(n-1) per family).
    l=isqrt(2*(n-1)-1)+1; G=[]; profiles=[]; W=Counter()
    def generic(m,d):
        c=d+1+W[m,d]; W[m,d]+=1
        assert c<n
        return {i*n+i for i in range(1,d+1)}|{n+c}
    for family,i,variant in product(range(2),range(1,n),range(2)):
        p,q=divmod(2*(i-1)+variant,l)
        if family==0: sizes=(2,3+p,3+2*l+q)
        else: sizes=(3+l+p,2,3+2*l+q)
        g=[]
        for m,d in enumerate(sizes):
            if m==family:
                s={0,i*n+i}
                if variant: s.add(i*n)
            else:s=generic(m,d)
            g.append({a:1 for a in s})
        G.append(tuple(g));profiles.append(sizes)
    assert len(set(profiles))==len(G)
    preserving=[p for p in permutations(range(3))
                if {tuple(q[i] for i in p) for q in profiles}==set(profiles)]
    assert preserving==[(0,1,2)]
    quo=[set() for _ in range(3)]
    for g,sz in zip(G,profiles):
        for m,s in enumerate(g):
            q=tuple(i for i in sorted(s) if i>=n)
            assert q and q not in quo[m]
            quo[m].add(q)
            assert all(mat_rank(s,n,p)==sz[m] for p in (2,3,5))
    return G,profiles,tuple(len(s) for s in quo)

def fvec(g,x,t,p):
    a=[(x>>i)&1 for i in range(4)]
    b=[(g>>j)&1 for j in range(t)]
    c=[0]*(t+3)
    for i,ai in enumerate(a):
        for j,bj in enumerate(b):c[i+j]=(c[i+j]+ai*bj)%p
    return a+c

def shift_rank(v,n,p):
    return rank([{i+j:c for j,c in enumerate(v) if c and i+j<n} for i in range(n)],p)

def run():
    n=80
    E=[(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)]
    H=NCL(E,[1]*4+[2]*5); assert max(H.shape)<=n
    G,profiles,qp=signed_rigid_guards(n)
    T={(i*n+j,j*n+k,k*n+i):1 for i,j,k in product(range(n),repeat=3)}
    A=Counter(T); A.subtract(H.base); A.subtract(expand(G))
    # Work in the integers at the anchor stage; split signs into unit terms.
    # The stencil identity then works over every field by specialization.
    R={q:v for q,v in A.items() if v}
    M=sum(abs(v) for v in R.values()); t=max(1,(M-1).bit_length()); d=t+7
    rmax=max(max(p) for p in profiles)
    assert n-d>rmax+1
    glued=Counter(R); glued.update(H.base); glued.update(expand(G))
    assert {q:v for q,v in glued.items() if v}==T
    # Every squarefree monomial of degree at most three has zero signed cube
    # moment over Z. This tests each coefficient pattern needed by the exact
    # stencil identity, not any selection of physical output coefficients.
    moments={m:sum((-1 if x.bit_count()%2 else 1) for x in range(16) if x&m==m)
             for m in range(16) if m.bit_count()<4}
    assert all(v==0 for v in moments.values())
    gs=sorted({0,1,2,3,127,255,M//2,M-1,(1<<t)-1})
    ver=[]
    for p in (2,3,5):
        for g in gs:
            basis=[fvec(g,1<<i,t,p) for i in range(4)]
            for x in range(1,16):
                v=fvec(g,x,t,p)
                assert v==[sum(basis[i][j] for i in range(4) if x>>i&1)%p for j in range(d)]
                ver.append(shift_rank(v,n,p))
        for i in range(d):
            b=[int(j==i) for j in range(d)]
            assert shift_rank(b,n,p)==n-i
        c=[1]+[0]*(d-2)+[1]
        for a,b in product(gs,repeat=2):
            if a==b:continue
            v=[(u-w)%p for u,w in zip(fvec(a,3,t,p),fvec(b,3,t,p))]
            nu=next(i for i,x in enumerate(v) if x)
            assert shift_rank(v,n,p)==n-nu
    return dict(n=n,brent_coefficients=n**6,nonzero_ordinary=len(T),coordinate_anchors=M,
                exact_ballast_terms=15*M+len(G),guards=len(G),guard_profile_max=rmax,
                guard_unique_projections=qp,mode_permutations_preserving_guards=1,
                feature_length=d,all_nonzero_feature_rank_lower=n-d+1,
                residual_factor_rank_lower=n-d,cube_moments=len(moments),
                sampled_feature_arithmetic=len(ver),input_anchor_digest=
                    hashlib.sha256(repr(sorted(R.items())).encode()).hexdigest())

if __name__=='__main__':print(json.dumps(run(),sort_keys=True,separators=(',',':')))
