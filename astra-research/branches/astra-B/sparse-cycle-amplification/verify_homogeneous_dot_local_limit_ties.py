#!/usr/bin/env python3
"""Replay homogeneous exact lattice laws with carry-free integer powers."""
from collections import Counter
import json
from math import exp, log2, pi, sqrt
from pathlib import Path

from verify_selected_uniform_exact_midpoint_intensity import midpoint


def exact(p,w):
    H=1<<(p-1)
    Q=Counter(x*y-H*H for x in range(H,2*H) for y in range(H,2*H))
    m=max(Q)
    digits=(2*w*(p-1)+1+7)//8
    raw=bytearray(digits*(m+1))
    rev=bytearray(digits*(m+1))
    for k,v in Q.items():
        raw[digits*k:digits*(k+1)]=v.to_bytes(digits,'little')
        rev[digits*(m-k):digits*(m-k+1)]=v.to_bytes(digits,'little')
    a=int.from_bytes(raw,'little')
    b=int.from_bytes(rev,'little')
    pol=a**(w//2)
    total=H**(2*w)
    mu=(3*H-1)**2/4
    second=(sum(x*x for x in range(H,2*H))/H)**2
    sigma=sqrt(second-mu*mu)
    rho=sigma*sqrt(w)
    result=[]
    for tag,mul,offset,center in [('positive',pol*pol,w*H*H,w*mu),
                                   ('balanced',pol*(b**(w//2)),-m*w//2,0)]:
        arr=mul.to_bytes(digits*(m*w+1),'little')
        actual=ties=sum_raw=0
        err=0.0
        bins=set()
        for k in range(m*w+1):
            c=int.from_bytes(arr[digits*k:digits*(k+1)],'little')
            x=k+offset
            z=(x-center)/rho
            ref=exp(-0.5*z*z)/(rho*sqrt(2*pi))
            err=max(err,abs(c/total-ref))
            if c and midpoint(x,p):
                ties+=c
                bins.add((1 if x>0 else -1,abs(x).bit_length()-1-2*(p-1)))
            actual+=c
            sum_raw+=c*x
        assert actual==total and sum_raw*4==int(center*4)*total
        assert ties>0 and err*H*H*w<10
        result.append(dict(kind=tag, ties=ties, bins=len(bins),probability=ties/total,
                           local_limit_error_scaled=round(err*H*H*w,6),
                           tie_rate_scaled=round(ties/total*(H*w if tag=='positive'
                                                             else H*sqrt(w)/(p+log2(w))),6)))
    return dict(p=p,width=w,actual_product_lattice_points=w*m+1,total_input_tuples=total,masks=result)


if __name__=="__main__":
    report=[exact(p,w) for p,w in [(4,8),(4,16),(4,48),(5,8),(5,24),(6,8),(6,12),(7,8)]]
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("HOMOGENEOUS-DOT-LOCAL-LIMIT-AND-SHARP-TIE-INTENSITY-REPLAY.json").write_text(result)
    for d in report:
        print(d["p"],d["width"],d["actual_product_lattice_points"],[(v["kind"],v["tie_rate_scaled"],v["local_limit_error_scaled"]) for v in d["masks"]])
