#!/usr/bin/env python3
"""Replay exact residue-profile max-witness counts and rounding-cell guards."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json

RNG=Random(625041)


def pow2(e):
    return Fraction(1<<e) if e>=0 else Fraction(1,1<<-e)


def efloor(x):
    e=x.numerator.bit_length()-x.denominator.bit_length()
    return e if x>=pow2(e) else e-1


def rn(x,p):
    if not x:
        return x
    g=pow2(efloor(x)-p+1)
    v=x/g
    a,b=divmod(v.numerator,v.denominator)
    if 2*b>v.denominator or (2*b==v.denominator and a%2):
        a+=1
    return a*g


def bit_terms(row,p,B):
    C=defaultdict(list)
    for k,(m,u) in enumerate(row):
        for r in range(p):
            if (m>>r)&1:
                C[r,(u+r)%B].append((k,u+r))
    return C


def bounds(A,C,p,t):
    w=len(A)
    L=p+t+(w*p*p-1).bit_length()+1
    B=L+1
    true=Counter()
    for (m,u),(n,v) in zip(A,C):
        for r,s in ((r,s) for r in range(p) if m>>r&1 for s in range(p) if n>>s&1):
            true[u+v+r+s]+=1
    if not true:
        return Fraction(0),Fraction(0),Fraction(0),Counter(zero_outputs=1)
    M=max(u+v+m.bit_length()+n.bit_length()-2
          for (m,u),(n,v) in zip(A,C) if m and n)
    assert M==max(true)
    left=bit_terms(A,p,B)
    right=bit_terms(C,p,B)
    actual=Counter()
    meta=Counter()
    for al,bl in left.items():
        for ar,br in right.items():
            hits=[u+v for i,u in bl for j,v in br if i==j]
            if not hits:
                continue
            assert len({d%B for d in hits})==1
            q=max(hits)
            c=hits.count(q)
            if M-L<=q<=M:
                actual[q]+=c
            meta['counted_profile_outputs']+=1
            meta['same_residue_lower_terms']+=len(hits)-c
    assert actual=={d:c for d,c in true.items() if M-L<=d<=M}
    meta['retained_window_coeffs']=len(actual)
    lower=sum((c*pow2(d) for d,c in actual.items()),Fraction(0))
    upper=lower+w*p*p*pow2(M-L-1)
    truth=sum((c*pow2(d) for d,c in true.items()),Fraction(0))
    assert lower<=truth<=upper and upper-lower<=pow2(M-p-t-2)
    if rn(lower,p)==rn(upper,p):
        assert rn(lower,p)==rn(truth,p)
        meta['certified_nonzero_roundings']+=1
    else:
        meta['ambiguities_kept_for_fallback']+=1
    return lower,upper,truth,meta


def fixture(p,t,w,L,R):
    A=[[(RNG.randrange(0,1<<p),RNG.randrange(-90,98)) for _ in range(w)] for i in range(L)]
    B=[[(RNG.randrange(0,1<<p),RNG.randrange(-90,98)) for _ in range(w)] for j in range(R)]
    A[0]=[(0,0)]*w
    B[0]=[(0,0)]*w
    A[1]=[(1,-111000),(31,-111002)]+[(0,0)]*(w-2)
    B[1]=[(1,110000),(1,109900)]+[(0,0)]*(w-2)
    total=Counter()
    for i,j in product(range(L),range(R)):
        if (i*j+2*i+3*j)%7>4 and i!=j:
            continue
        _,_,_,meta=bounds(A[i],B[j],p,t)
        total.update(meta)
        total['outputs']+=1
    return dict(p=p,t=t,w=w,**total)


def directed():
    p,t,w=6,3,44
    vectors=[]
    for d in [-2000,-50000,0,1800]:
        vectors.append([(1,d),(1,d-p),(1,d-42)]+[(0,0)]*(w-3))
        vectors.append([(1,d)]+[(1,d-i) for i in range(p+1,p+w)])
        vectors.append([(1,d),(1,d-p)]+[(0,0)]*(w-2))
    total=Counter()
    for j,A in enumerate(vectors):
        low,high,truth,meta=bounds(A,[(1,0)]*w,p,t)
        assert rn(low,p)!=rn(high,p)
        total.update(meta)
        total['unsafe_lower_round_falsified']+=rn(low,p)!=rn(truth,p)
    assert total['unsafe_lower_round_falsified']==4
    return dict(total)


def backward():
    total=Counter()
    for p,w in [(4,4),(9,17),(17,33)]:
        M=110
        g=p+(w-1).bit_length()+10
        for trial in range(75):
            A=[None if RNG.randrange(3)==0 else RNG.randrange(-M,M,11) for _ in range(w)]
            B=[None if RNG.randrange(3)==0 else RNG.randrange(-M,M,11) for _ in range(w)]
            T=[a+b for a,b in zip(A,B) if a is not None and b is not None]
            if trial%4==0:
                A=B=[-100+i for i in range(w)]
                B=B[::-1]
                T=[a+b for a,b in zip(A,B)]
            S=sum((pow2(-g*(a+b+2*M+1)+2) for a,b in zip(A,B)
                   if a is not None and b is not None),Fraction(0))
            out=rn(S,p)
            if not T:
                assert S==out==0
                total['infinite_counted_minima']+=1
            else:
                e=efloor(out)
                h=e//g
                m=-h-2*M-1
                d=g*h+2
                c=out/pow2(d)
                assert m==min(T) and c==T.count(m)
                total['exact_counted_minima']+=1
                total['nontrivial_multiplicity']+=c>1
    return dict(total)


if __name__=="__main__":
    report=dict(masks=[fixture(6,3,9,10,9),fixture(12,5,21,8,7)],
                direct_midpoints=directed(),backward=backward())
    out=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-ROBUST-CORRECT-ROUNDING-COUNTED-MINPLUS-REPLAY.json").write_text(out)
    print(out,end="")
