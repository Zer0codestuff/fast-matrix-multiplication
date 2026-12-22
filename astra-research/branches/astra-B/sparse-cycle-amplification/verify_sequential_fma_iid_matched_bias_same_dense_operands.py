#!/usr/bin/env python3
"""Exact sequential FMA, separate and arbitrary tie trajectories."""
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random


def one(X,Y,H,W,mode,q):
    # W stores an actual p-bit partial sum in H^2 numerator units.
    pre=W+H*H+H*(X+Y)+(X*Y if mode else 0)
    grid=1<<((pre//(H*H)).bit_length()-1)
    D=H*grid
    t,r=divmod(pre,D)
    out=(t+int(2*r>D or (2*r==D and t%2!=q)))*D
    return out,pre,grid,r*2==D


def check(xs,ys,H,modes,qs):
    w=len(xs)
    W=0
    gt=0
    prev=0
    local_off_grid=0
    all_inactive=0
    all_active=0
    ties=0
    changes=0
    monotone=0
    charge=F(0)
    for i,(X,Y,mode,q) in enumerate(zip(xs,ys,modes,qs),start=1):
        U=F(X+Y)+ (F(X*Y,H) if mode else 0)
        Z=F(X+Y)+F(1,8)
        out,pre,grid,tie=one(X,Y,H,W,mode,q)
        d=F(out-W,H)-H
        assert pre>prev and i <= F(pre,H*H) <= 2*i
        assert i/2<=grid<=2*i and H%grid==0
        monotone+=1
        assert grid>=gt and out>=i*H*H
        if grid>gt:
            changes+=1
            if U<F(grid,2) and d>0: local_off_grid+=1
            assert d<=U+F(grid,2)
        elif U<F(grid,2):
            assert d==0
            all_inactive+=1
        else:
            assert d<=2*U
            all_active+=1
        if Z>=F(i,4): charge+=2*Z
        ties+=tie
        W=out
        gt=grid
        prev=pre
    excess=F(W,H)-w*H
    assert 0<=excess<=4*w+charge
    return dict(w=w,changes=changes,transition_positive_small=local_off_grid,stationary_inactive=all_inactive,
                stationary_active=all_active,ties=ties,monotone=monotone,
                excess=str(excess),charge_without_transitions=str(charge),
                transition_omission_mutant_failed=excess>charge)


def main():
    rng=Random(513496897)
    rows=[]
    for D in (8,16,32,64):
        H=2*D*D
        w=4*D
        for t in range(32):
            def get():
                if t%2==0:
                    return [rng.randrange(D//2+1) for i in range(w)]
                return [rng.randrange(D//2+1) if rng.randrange(6)==0 else rng.randrange(2) for i in range(w)]
            X,Y=get(),get()
            for a,b in product_modes(w,rng):
                rows.append(check(X,Y,H,a,b))
    w=32; H=2*8*8
    ctrl=check([1]+[0]*(w-1),[0]*w,H,[True]*w,[1]*w)
    assert ctrl['transition_omission_mutant_failed']
    report=dict(trajectories=len(rows),full_ledger={k:sum(r[k] for r in rows) for k in
                ('w','changes','transition_positive_small','stationary_inactive','stationary_active','ties','monotone')},
                omission_mutant_control=ctrl)
    return report


def product_modes(w,rng):
    for mode in (False,True):
        for tie in (0,1):
            yield [mode]*w,[tie]*w
    yield [bool(rng.randrange(2)) for _ in range(w)],[rng.randrange(2) for _ in range(w)]


if __name__=='__main__':
    s=json.dumps(main(),indent=2,sort_keys=True)+'\n'
    Path('SEQUENTIAL-FMA-IID-MATCHED-BIAS-SAME-DENSE-OPERANDS-REPLAY.json').write_text(s)
    print(s,end='')
