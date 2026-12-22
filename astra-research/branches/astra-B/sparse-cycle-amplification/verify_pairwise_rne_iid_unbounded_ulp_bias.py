#!/usr/bin/env python3
"""Exact sanity checks for the integer-grid and rare-tail bridge."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random
import json
from pathlib import Path


def half(x):
    a,b=divmod(x,2)
    return a+int(b and a&1)


def tree(xs):
    a=list(xs)
    while len(a)>1:
        a=[half(x+y) for x,y in zip(a[::2],a[1::2])]
    return a[0]


def probe_sparse():
    traffic=halvings=0
    for v in product((0,1,2,7),repeat=8):
        J=sum(x!=0 for x in v)
        assert abs(F(tree(v))-F(sum(v),8))<=J
        traffic+=1
    for h in range(1,13):
        for z in range(1<<(h-1)):
            a=z
            for _ in range(h): a=half(a)
            assert a==0
            halvings+=1
    return dict(traffic=traffic,isolated_halve=halvings)


def powers(D):
    N=4*D
    PMF={0:32*D-1,D:1}
    den=32*D
    for k in range(N.bit_length()-1):
        p=Counter()
        for a,u in PMF.items():
            for b,v in PMF.items():
                p[half(a+b)]+=u*v
        PMF=p
        den*=den
    assert sum(PMF.values())==den
    M=F(sum(p*x*x for x,p in PMF.items()),den)
    assert M<=F(1,16)
    return dict(D=D,width=N,mean_input=str(F(1,32)),pairwise_mean=float(F(sum(p*x for x,p in PMF.items()),den)),
                second_moment=float(M),denominator_bits=den.bit_length())


def synthetic_bridge():
    D0=1;D=64;B=16;N=4*D
    RNG=Random(49483)
    c=isolated=0
    for _ in range(1200):
        Z=[RNG.randrange(45)==0 for j in range(N)]
        defects=[RNG.randrange(16)==0 for i in range(RNG.randrange(1,9))]+[False]*N
        defects=defects[:N]
        tail=RNG.randrange(N)
        defects=defects[-tail:]+defects[:-tail] if tail else defects
        Y=[D if e else a for a,e in zip(Z,defects)]
        L=sum(defects)
        K=sum(tree(Z[i:i+B])!=0 for i in range(0,N,B))
        J=L+K
        X=tree(Y)
        assert X <= (1+F(D,N)+F(D0+2)*B/N)*L + (1+F(D0*B,N))*K
        if J<=1:
            assert X==0
            isolated+=1
        c+=1
    return dict(tree_fixtures=c,single_or_no_defect=isolated)


def constants():
    assert F(8,9)+F(10,9)*F(1,16)==F(23,24)
    assert F(23,24)**17<F(1,2)
    assert F(133,8192)<F(1,12)
    assert F(1,8)+F(1,4*16**4)<F(13,100)
    assert F(32,9)*F(13,100)**2<F(1,16)
    rows=[]
    for j in range(1,8):
        a=4*128**(j-1)
        new_exp=128*a
        b_exp=new_exp-3*a
        stab_exp=a+2
        assert b_exp-stab_exp>=119*a
        rows.append(dict(j=j,log2_D=new_exp,log2_B=b_exp,log2_w=new_exp+2,
                         precision_min=new_exp+3,mean_lower=str(F(j,64))))
    return rows


if __name__=='__main__':
    report=dict(literal_checks=probe_sparse(),fixed_grid_exact_laws=[powers(D) for D in (4,8,16,32,64,128)],
                bridge_lemmas=synthetic_bridge(),large_scale_exact_constants=constants())
    s=json.dumps(report,indent=2,sort_keys=True)+'\n'
    Path('PAIRWISE-RNE-IID-UNBOUNDED-ULP-BIAS-REPLAY.json').write_text(s)
    print(s,end='')
