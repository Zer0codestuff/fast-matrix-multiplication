#!/usr/bin/env python3
"""Replay exact ties-even phase table and true-versus-fixed binage moments."""
from collections import Counter
from fractions import Fraction
from math import floor,log2
from pathlib import Path
import json

from verify_homogeneous_actual_rne_phase_transition import rndiff


def error(W,D):
    q,r=divmod(W,D)
    if 2*r>D or (2*r==D and q&1):
        q+=1
    return q*D-W


def tables():
    checked=0
    for v in range(1,14):
        D=1<<v
        tab=[error(x,D) for x in range(2*D)]
        assert all(error(x-2*D,D)==error(x,D)==error(x+2*D,D) for x in range(2*D))
        assert not sum(tab)
        assert Fraction(sum(x*x for x in tab),2*D**3)==Fraction(D*D+2,12*D*D)
        assert tab[D//2]!=tab[3*D//2]
        checked+=2*D
    return checked


def moments(p,w):
    H=1<<(p-1)
    Q=Counter(x*y-H*H for x in range(H,2*H) for y in range(H,2*H))
    m=max(Q)
    slot=(2*w*(p-1)+1+7)//8
    raw=bytearray(slot*(m+1))
    for k,v in Q.items():
        raw[slot*k:slot*(k+1)]=v.to_bytes(slot,'little')
    a=int.from_bytes(raw,'little')
    arr=(a**w).to_bytes(slot*(m*w+1),'little')
    mu=w*(3*H-1)**2/4
    j=floor(log2(mu/H**2))
    D=H*(1<<j)
    data=Counter()
    for k in range(m*w+1):
        c=int.from_bytes(arr[slot*k:slot*(k+1)],'little')
        W=w*H*H+k
        true,DD=rndiff(W,p)
        fixed=error(W,D)
        if DD==D:
            assert fixed==true
        else:
            data['off']+=c
        data['fixed_mean']+=c*fixed
        data['true_mean']+=c*true
        data['fixed2']+=c*fixed*fixed
        data['true2']+=c*true*true
        data['total']+=c
    assert data['total']==H**(2*w)
    assert abs(data['fixed_mean']-data['true_mean'])<=3*D*data['off']
    assert abs(data['fixed2']-data['true2'])<=8*D*D*data['off']
    return dict(p=p,w=w,stable_grid=D,lattice_bins=m*w+1,off_bin_prob=data['off']/data['total'],
                uniform_square=float(Fraction(D*D+2,12*D*D)),
                fixed_square=float(Fraction(data['fixed2'],data['total']*D*D)),
                real_square=float(Fraction(data['true2'],data['total']*D*D)))


if __name__=="__main__":
    report=dict(exact_phase_table_entries=tables(),
                diagnostics=[moments(p,w) for p,w in [(4,9),(4,20),(4,88),(5,11),(5,24),(6,13),(7,18)]])
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-POSITIVE-FIXED-BINADE-ROUNDING-ISOTROPY-REPLAY.json").write_text(result)
    print(result,end="")
