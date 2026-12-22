#!/usr/bin/env python3
"""Exact continuous sawtooth integrals and half-shell Fourier non-alias checks."""
from fractions import Fraction as F
from collections import defaultdict
from math import floor,ceil,lcm
from random import Random
import json
from verify_masked_actual_rne_digital_torus import p2,exponent

def integra(q,c,C,betas):
    s=[p2(exponent(abs(q*t))+1) for t in c]
    L=lcm(*(x.denominator for x in [t/v for t,v in zip(c,s)]))
    a=[int(L*t/v) for t,v in zip(c,s)]
    J={F(0),F(1)}
    for t,b in zip(a,betas):
        for k in range(floor(min(b,b+t))-1,ceil(max(b,b+t))+1):
            x=(k+F(1,2)-b)/t
            if 0<x<1: J.add(x)
    v=[sum(t*w[j] for t,w in zip(c,C)) for j in range(len(C[0]))]
    slope=[-L*y for y in v]; v2=sum(x*x for x in v)
    total=F(0); mean=[F(0) for _ in v]
    for x,y in zip(sorted(J),sorted(J)[1:]):
        z=(x+y)/2; ell=y-x
        vals=[round(t*z+b)-(t*z+b) for t,b in zip(a,betas)]
        midpoint=[sum(st*w[j]*fv for st,w,fv in zip(s,C,vals)) for j in range(len(v))]
        total+=ell*sum(y*y for y in midpoint)+ell**3*sum(y*y for y in slope)/12
        mean=[b+ell*m for b,m in zip(mean,midpoint)]
    assert not any(mean)
    return total,v2,a,s,L

def main():
    rr=Random(1337); cases=0; four=0; mixed=0; exact_alias=0
    for _ in range(160):
        q=F(rr.randrange(1,31),2**rr.randrange(4))
        n=rr.randrange(1,7)
        c=[rr.choice((-1,1))*F(rr.randrange(1,18),2**rr.randrange(4)) for i in range(n)]
        C=[[F(rr.randrange(-7,8),rr.randrange(1,5)) for j in range(3)] for i in range(n)]
        for shifted in (False,True):
            b=[F(rr.randrange(13),13) if shifted else F(0) for _ in range(n)]
            moment,v2,a,s,L=integra(q,c,C,b)
            assert max(map(abs,a))<2*min(map(abs,a))
            assert moment>=q*q*v2/(12*n*n)
            cases+=1
            if shifted: mixed+=1; continue
            U=defaultdict(lambda:[F(0)]*3)
            for x,sp,cc in zip(a,s,C):
                U[abs(x)]=[v + (1 if x>0 else -1)*sp*t for v,t in zip(U[abs(x)],cc)]
            exact_alias+=sum(1 for x in U for y in U if x!=y and x%y==0)
            assert not exact_alias
            assert moment>=F(49,968)*sum(sum(t*t for t in v) for v in U.values()) # use pi <22/7
            four+=1
    n=4; qq=F(15,8)
    z,V,_,_,_=integra(qq,[F(1)]*n,[[F(1,n)] for _ in range(n)],[F(j,n) for j in range(n)])
    assert z==F(1,48) and z <F(49,968)*qq*qq*V/n
    print(json.dumps(dict(total_exact_integral_cases=cases,shifted_cases=mixed,unshifted_Fourier_floor_checks=four,
        cross_frequency_aliases=exact_alias,shifted_duplicate_fourier_mutant_integral=str(z)),indent=2))
if __name__=="__main__":main()
