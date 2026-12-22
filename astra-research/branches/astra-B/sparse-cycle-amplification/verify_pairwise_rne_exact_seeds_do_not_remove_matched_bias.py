#!/usr/bin/env python3
"""Exact seed CDF envelopes and literal fused/seeded influence checks."""
from fractions import Fraction as F
from math import comb
from random import Random
import json
from pathlib import Path
from verify_pairwise_rne_iid_linear_precision_bias import tree


def rnd(n,d,target):
    q,r=divmod(n,d)
    return q+int(2*r>d or (2*r==d and q%2!=target))


def exact_envelopes():
    vals=[]
    for a,b,c in ((5,93,2),(30,63,7)):
        den=100
        for _ in range(12):
            a,b,c=a*a+2*a*b,b*b+2*a*c,c*c+2*b*c
            den*=den
        v=F(b+4*c,den)
        assert v<F(1,16) and a+b+c==den
        vals.append(dict(moment_display=float(v),numerator_bits=v.numerator.bit_length(),
                         denominator_bits=v.denominator.bit_length()))
    assert 2*F(49,52)**(1<<12)<F(1,16)
    return vals


def cdf():
    rows=[]
    for r in (4,8,16,32,64,128,256):
        counts=[comb(2*r,k)*3**(2*r-k) for k in range(2*r+1)]
        den=4**(2*r)
        assert sum(counts)==den
        lower=F(sum(counts[:r//2]),den)
        upper=F(sum(counts[r//2+1:]),den)
        tail=F(sum(counts[3*r//2:]),den)
        assert min(lower,upper)>F(3,52) and tail<F(1,50)
        rows.append(dict(r=r,below_half=float(lower),above_half=float(upper),at_least_three_halves=float(tail)))
    return rows


def seed(xs,ys,H,r,q,fused=False):
    if fused:
        assert r==2
        n=H*(sum(xs)+sum(ys))+xs[0]*ys[0]
    else:
        n=sum(H*(x+y)+x*y for x,y in zip(xs,ys))
    return rnd(n,r*H,q)


def literal():
    g=Random(51349671)
    counts={}
    for r,fused in ((1,False),(2,False),(2,True),(4,False),(8,False),(16,False)):
        B=16*r
        D=128; H=2*D*D
        tests=0
        for _ in range(256):
            X=[g.randrange(D//2+1) for i in range(B)]
            Y=[g.randrange(D//2+1) for i in range(B)]
            pos=g.randrange(B)
            if g.randrange(2): X2=X.copy();Y2=Y; X2[pos]=D//2
            else: X2=X;Y2=Y.copy();Y2[pos]=D//2
            for q in (0,1):
                children=[seed(X[i:i+r],Y[i:i+r],H,r,q,fused) for i in range(0,B,r)]
                changed=[seed(X2[i:i+r],Y2[i:i+r],H,r,q,fused) for i in range(0,B,r)]
                assert 0<=tree(changed,q)-tree(children,q)<=F(D,2*B)+2
                tests+=1
        counts[f'{r}:fused={fused}']=tests
    return counts


def scales():
    vals=[]
    for rb in (0,1,6,23,100):
        for j in (1,2,20,200):
            logD=10+rb+261*j
            logw=logD+2
            p=2*logD+2
            assert logw-rb==12+261*j and p==2*logw-2
            vals.append(dict(log2_r=rb,j=j,log2_w=logw,p=p,mu_lower=str(F(j,128))))
    return vals


if __name__=='__main__':
    out=dict(initial_exact_envelopes=exact_envelopes(),finite_cdfs=cdf(),
             single_factor_flag_literal=literal(),scale= scales())
    s=json.dumps(out,indent=2,sort_keys=True)+'\n'
    Path('PAIRWISE-RNE-EXACT-SEEDS-DO-NOT-REMOVE-MATCHED-BIAS-REPLAY.json').write_text(s)
    print(s,end='')
