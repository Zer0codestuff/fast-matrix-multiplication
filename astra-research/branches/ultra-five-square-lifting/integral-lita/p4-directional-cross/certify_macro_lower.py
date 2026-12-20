#!/usr/bin/env python3
"""Directed exact comparisons for volume, face and long-ray macro barriers."""
from fractions import Fraction as Q
import json,sys
from pathlib import Path
from certify_type_spectral import logi
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'grouped-cross-cycle'))
from p4_exact_critical import cert
from lita_fork_drift import add,sub,mul,pow_bounds,I,exp_bounds

def signs(f,l,h):
    a,b=f(Q(l)),f(Q(h))
    assert a[0]>0>b[1]
    return [l,h],[[str(x)for x in Z]for Z in (a,b)]
def check(s,r,c,b,E,V,L):
    C=cert(s,r,c,b,*E)
    nr=r-12*c-6*b
    def vol(e):
        return sub(add(I(nr),mul(I(6*c+3*b),pow_bounds(2,I(e/3)))),pow_bounds(s,I(e)))
    def long(e):
        alpha=(e-1)/2;Z=pow_bounds(2,I(alpha))
        Y=add(I(1),pow_bounds(2,I(1/alpha)))
        h=exp_bounds(mul(I(alpha),logi(Y)))
        W=add(I(nr+2*b+2*c),add(mul(I(2*c+2*b),Z),mul(I(2*c),h)))
        return sub(W,pow_bounds(s,I(e)))
    return C|dict(volume=signs(vol,*V),long=signs(long,*L))
if __name__=="__main__":
    for w in [(30,11874,209,0,("2.75508300705","2.75508300706"),
               ("2.7550343536","2.7550343538"),("2.75444732550","2.75444732555")),
              (30,11877,210,0,("2.75514263728","2.75514263731"),
               ("2.75509378116","2.75509378120"),("2.75450413754","2.75450413759")),
              (32,14183,240,0,("2.75517989273","2.75517989276"),
               ("2.75513408213","2.75513408217"),("2.75458120384","2.75458120389"))]:
        C=check(*w);print(json.dumps(C,sort_keys=True),flush=True)
