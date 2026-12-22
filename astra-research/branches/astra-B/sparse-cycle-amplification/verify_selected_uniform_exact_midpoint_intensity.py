#!/usr/bin/env python3
"""Replay conditional midpoint intensity by exact integers and interval counts."""
from fractions import Fraction
from pathlib import Path
import json


def midpoint(N,p):
    N=abs(N)
    if not N:
        return False
    return N.bit_length()-((N&-N).bit_length()-1)==p+1


def ceil(q):
    return -((-q.numerator)//q.denominator)


def count_val(lo,hi,s):
    step=1<<(s+1)
    first=1<<s
    return (hi-first)//step-(lo-1-first)//step


def interval(Y,H,j):
    t=Fraction(1,1<<-j)
    lo=ceil((2+t)*H*H/Y)
    hi=ceil((2+2*t)*H*H/Y)-1
    return lo,hi


def small_exhaustive():
    result=[]
    for p in (4,5,6,7,8,9,10,11):
        H=1<<(p-1)
        plain=signed=negative_bins=0
        for X in range(H,2*H):
            for Y in range(H,2*H):
                raw=X*Y
                q=raw-2*H*H
                plain+=midpoint(raw,p)
                val=midpoint(q,p)
                signed+=val
                negative_bins+=val and abs(q)<H*H
        assert signed>=plain and negative_bins
        result.append(dict(p=p,physical_pairs=H*H,unshifted=plain,signed=signed,signed_low_bin=negative_bins))
    return result


def restricted():
    out=[]
    for p in (13,14,15,16,24,31,44):
        H=1<<(p-1)
        ncheck=nactual=certified=0
        for r in range(3,(p-1)//2+1):
            Y0=5*H//4+(1<<r)
            Ystop=3*H//2
            Ys=range(Y0,Ystop,1<<(r+1))
            assert len(Ys)==H//(1<<(r+3))
            probes=Ys if p<=16 else sorted(set(Ys[k] for k in (0,len(Ys)//3,len(Ys)//2,len(Ys)-1)))
            for j in range(-p+2+r,-3):
                certified+=len(Ys)*(1<<(r-1))
                for Y in probes:
                    lo,hi=interval(Y,H,j)
                    s=p-2+j-r
                    X0=lo+(((1<<s)-lo)%(1<<(s+1)))
                    X1=hi-((hi-(1<<s))%(1<<(s+1)))
                    assert H<=lo<=X0<=X1<=hi<2*H
                    assert count_val(lo,hi,s)>=1<<(r-1)
                    assert X1==X0+(count_val(lo,hi,s)-1)*(1<<(s+1))
                    assert all(midpoint(X*Y-2*H*H,p) for X in (X0,X1))
                    ncheck+=1
                    nactual+=count_val(lo,hi,s)
        if p>=24:
            assert 192*certified>=p*p*H
        out.append(dict(p=p,validated_residue_intervals=ncheck,actual_ties_in_test_intervals=nactual,
                        analytic_lower_total_pairs=certified))
    return out


if __name__=="__main__":
    report=dict(exhaustive=small_exhaustive(),restricted=restricted())
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-UNIFORM-EXACT-MIDPOINT-INTENSITY-REPLAY.json").write_text(result)
    print(result,end="")
