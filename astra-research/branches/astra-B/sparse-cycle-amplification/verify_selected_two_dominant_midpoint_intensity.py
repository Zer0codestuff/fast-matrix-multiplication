#!/usr/bin/env python3
"""Replay exact two-product tie counts by carry-free integer convolution."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

from verify_selected_uniform_exact_midpoint_intensity import midpoint,ceil


def observed(p):
    H=1<<(p-1)
    Q=Counter(x*y for x in range(H,2*H) for y in range(H,2*H))
    m=max(Q)
    slot=(4*(p-1)+1+7)//8
    raw=bytearray(slot*(m+1))
    rev=bytearray(slot*(m+1))
    for k,v in Q.items():
        raw[slot*k:slot*(k+1)]=v.to_bytes(slot,'little')
        rev[slot*(m-k):slot*(m-k+1)]=v.to_bytes(slot,'little')
    a=int.from_bytes(raw,'little')
    b=int.from_bytes(rev,'little')
    output={}
    for tag,mul,offset in [('all_positive',a*a,0),('signed_difference',a*b,m)]:
        data=mul.to_bytes(slot*(2*m+1),'little')
        tally=0
        total=0
        mid_bins=Counter()
        for k in range(2*m+1):
            c=int.from_bytes(data[slot*k:slot*(k+1)],'little')
            total+=c
            if c and midpoint(k-offset,p):
                tally+=c
                mid_bins[abs(k-offset).bit_length()-1-2*(p-1)]+=c
        assert total==H**4 and tally
        output[tag]=dict(ties=tally,bins=dict(mid_bins))
    return dict(p=p,total_quadruples=H**4,unshifted_single_product=sum(v for k,v in Q.items() if midpoint(k,p)),**output)


def samples(values):
    return [values[k] for k in sorted({0,len(values)//2,len(values)-1})]


def positive(Y,Z,H,p):
    N=2*H
    h=H-Z
    assert h%8==0
    M=N//8
    x=(h//8)*pow(Y//8,-1,M)%M
    k=x+ceil(Fraction(H-x,M))*M
    assert H<=k<5*H//4
    q=k*Y+Z
    assert 2*H*H<=q<4*H*H and midpoint(q,p)
    return 1


def signed(Y,Z,H,p):
    count=0
    for j in range(-p+5,-3):
        t=Fraction(1,1<<-j)
        N=int(H*t)
        h=N//2+Z
        assert h%8==0
        M=N//8
        lo=ceil((Z+t*H*H)/Y)
        hi=ceil((Z+2*t*H*H)/Y)-1
        x=(h//8)*pow(Y//8,-1,M)%M
        k=x+ceil(Fraction(lo-x,M))*M
        r=x+(hi-x)//M*M
        assert H<=lo<=k<=r<=hi<2*H
        assert r>=k+3*M
        assert all(midpoint(v*Y-Z,p) for v in (k,r))
        count+=(r-k)//M+1
    return count


def restricted():
    out=[]
    for p in (12,16,24,36,49):
        H=1<<(p-1)
        p0=p1=0
        A=range(5*H//4+8,3*H//2,16)
        B=range(H+1,9*H//8,2)
        C=range(13*H//8,7*H//4,8)
        assert [len(A),len(B),len(C)]==[H//64,H//16,H//64]
        for Y,Y2,X2 in product(samples(A),samples(B),samples(C)):
            p0+=positive(Y,X2*Y2,H,p)
            p1+=signed(Y,X2*Y2,H,p)
        out.append(dict(p=p,positive_verified_witnesses=p0,signed_verified_witnesses=p1))
    return out


if __name__=="__main__":
    report=dict(exact_convolution=[observed(p) for p in range(4,10)],restricted=restricted())
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-TWO-DOMINANT-MANTISSA-MIDPOINTS-REPLAY.json").write_text(result)
    print(result,end="")
