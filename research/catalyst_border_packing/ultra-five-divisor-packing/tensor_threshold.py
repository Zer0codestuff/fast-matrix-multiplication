#!/usr/bin/env python3
"""Replay arbitrary exact activation thresholds using integer slot counts."""
from collections import Counter
from itertools import product
from math import comb
import json


def params(m):
    D=2**m-1;r=m*D*(D+1);b=D*D+2
    A=2*r-D;s=r*D+1
    assert A+D*s==r*b
    return D,r,b,A,s


def grouped(p,D,r,b,A,s):
    residual={b**p:r**p}; max_n=1
    for j in range(p,-1,-1):
        left=comb(p,j)*A**(p-j)*s**j;d=D**j
        out=Counter()
        for c,n in sorted(residual.items(),reverse=True):
            cap=c//d
            if cap and left:
                full=min(n,left//cap);left-=full*cap
                if full:
                    out[c-cap*d]+=full;n-=full
                if n and left:
                    assert left<cap
                    out[c-left*d]+=1;n-=1;left=0
            if n:out[c]+=n
        if left:return False,max_n
        residual=out;max_n=max(max_n,len(residual))
    assert residual=={0:r**p}
    return True,max_n


def check_formula(p,D,r,b,A,s):
    if (b*r-A)%D or (b*r-A)//D!=s:return
    if A<r or s*D<r*D*D:return
    exact,_=grouped(p,D,r,b,A,s)
    assert exact==(A**p>=r**p*pow(b,p,D))
    return exact


def run():
    out=[];nt=0;maximum=0
    for m in range(2,36):
        D,r,b,A,s=params(m);lo=[];hi=[]
        for p in range(1,2*m+1):
            yes,n=grouped(p,D,r,b,A,s);assert yes==(p>=m)
            assert yes==(A**p>=r**p*pow(b,p,D))
            if yes:hi.append(p)
            else:lo.append(p)
            nt+=1;maximum=max(maximum,n)
        if m<=5:
            out.append(dict(first=m,modulus=D,primitive_width=b,source_calls=r,
                            width_one_targets=A,large_targets=s,
                            tested_impossible=lo,tested_possible=hi))
    oracle=0
    for p,D,r,b,A in product(range(1,6),range(2,6),range(1,6),range(5,37),range(1,16)):
        if check_formula(p,D,r,b,A,(r*b-A)//D) is not None:oracle+=1
    return dict(thresholds=[2,35],checked_powers=nt,max_grouped_capacity_states=maximum,
          exhaustive_other_profiles=oracle,examples=out)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
