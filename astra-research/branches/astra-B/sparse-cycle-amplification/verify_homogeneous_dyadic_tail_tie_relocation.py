#!/usr/bin/env python3
"""Replay exact dyadic midpoint relocation and infinite-gap suppression."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json

from verify_selected_uniform_exact_midpoint_intensity import midpoint

RNG=Random(550812)


def validate_general():
    out=Counter()
    for p in (4,6,9,12):
        for g in range(1,p+7):
            for _ in range(9):
                a=(RNG.randrange(1<<(g-1))*2+1)
                n=RNG.randrange(-10,11)
                L=Fraction(1<<p,1<<g)
                B=(1<<p)+20 if g>p else 2*int(L)+20
                actual=0
                for W in range(-B,B+1):
                    N=((W+n)<<g)+a
                    got=midpoint(N,p)
                    expect=(1<<p)<=abs(N)<(1<<(p+1))
                    assert got==expect
                    actual+=got
                    out['exact_scalar_midpoint_classifications']+=1
                if g<=p:
                    assert actual==2*L
                else:
                    assert actual in (0,1)
                out['reduced_fractional_offsets']+=1
    return dict(out)


def div_counts():
    cases=0
    values=0
    for p in range(4,10):
        H=1<<(p-1)
        vals=Counter(((x*y)&-(x*y)).bit_length()-1 for x,y in product(range(H,2*H),repeat=2))
        values+=H*H
        for g in range(0,2*p+2):
            c=sum(h for k,h in vals.items() if k>=g)
            if g<=p-1:
                f=Fraction(g+2,1<<(g+1))
            elif g<=2*p-2:
                f=Fraction(2*p-g,1<<(g+1))
            else:
                f=0
            assert Fraction(c,H*H)==f
            cases+=1
    return dict(valued_products=values,exact_divisibilities=cases)


def product_hist(H):
    return Counter(x*y for x,y in product(range(H,2*H),repeat=2))


def signed_convolution(A,B,sign):
    C=Counter()
    for a,b in product(A,B):
        C[a+sign*b]+=A[a]*B[b]
    return C


def suppression():
    out=[]
    for p,w in [(4,2),(4,4),(5,2),(5,4)]:
        H=1<<(p-1)
        A=product_hist(H)
        B=signed_convolution(A,A,-1)
        W=B if w==2 else signed_convolution(B,B,1)
        G=3*p
        before=sum(h for k,h in W.items() if midpoint(k,p))
        one=sum(h for k,h in A.items() if midpoint(k,p))
        after=0
        for (u,m),(v,n) in product(W.items(),A.items()):
            num=(u<<G)+v
            hit=midpoint(num,p)
            assert hit==(u==0 and midpoint(v,p))
            after+=m*n*hit
        assert after==W.get(0,0)*one
        out.append(dict(p=p,w=w,source_distinct_numerators=len(W),weights=len(A),before=before,
                        zero_coefficient=W[0],tail_ties=one,after=after))
    return out


if __name__=="__main__":
    report=dict(general=validate_general(),divisibility=div_counts(),suppression=suppression())
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("HOMOGENEOUS-DOT-DYADIC-TAIL-TIE-RELOCATION-REPLAY.json").write_text(result)
    print(result,end="")
