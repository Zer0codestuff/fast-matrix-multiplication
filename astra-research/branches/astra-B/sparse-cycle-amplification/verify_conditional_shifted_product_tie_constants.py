#!/usr/bin/env python3
"""Exact counts of shifted product halfway values via valuation/residue intervals."""
from fractions import Fraction
from math import log
from pathlib import Path
import json

from verify_selected_uniform_exact_midpoint_intensity import midpoint,count_val


def efficient(p,C):
    H=1<<(p-1)
    K=int(C*H*H)
    assert Fraction(K)==C*H*H
    assert not K or (K&-K)>=1<<(p+1)
    total=0
    for y in range(H,2*H):
        r=(y&-y).bit_length()-1
        for j in range(max(-p+2+r,-p+2),2):
            s=p-2+j-r
            if s>=p:
                continue
            d=1<<(2*(p-1)+j)
            lo=max(H,(K+d+y-1)//y)
            hi=min(2*H-1,(K+2*d-1)//y)
            if lo<=hi:
                total+=count_val(lo,hi,s)
            lo=max(H,(K-2*d+1+y-1)//y)
            hi=min(2*H-1,(K-d)//y)
            if lo<=hi:
                total+=count_val(lo,hi,s)
    return total


def density(C):
    if C<1 or C>=4:
        return 0
    if C<=2:
        return log(float(C))
    return log(4/float(C))


if __name__=="__main__":
    report=[]
    for p in (6,8,10,12,14,16,17):
        H=1<<(p-1)
        for C in [Fraction(0),Fraction(3,2),Fraction(2),Fraction(5,2),Fraction(7,2)]:
            count=efficient(p,C)
            if p<=8:
                K=int(C*H*H)
                assert count==sum(midpoint(x*y-K,p) for x in range(H,2*H) for y in range(H,2*H))
            lead=log(2) if C==0 else density(C)
            units=p if C==0 else p*p
            report.append(dict(p=p,shift=str(C),exact_ties=count,denominator=H*H,
                               scaled=round(float(Fraction(count,H*H)*2**p/units),9),
                               predicted_constant=round(lead,9)))
    out=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("CONDITIONAL-SHIFTED-PRODUCT-TIE-LEADING-CONSTANT-REPLAY.json").write_text(out)
    for d in report[-5:]:
        print(d)
