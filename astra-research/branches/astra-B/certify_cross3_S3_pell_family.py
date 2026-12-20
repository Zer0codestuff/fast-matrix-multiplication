"""Explicit 11-product Q cross packet for Pell weights, plus p=2 and p=24."""
from pathlib import Path
from fractions import Fraction as F
import json
from itertools import product
from math import isqrt
from construct_cross3_S3_twofree_eleven import exact_archive,core,residual
from construct_cross3_S3_eleven import exact_archive as atomic

def pellarch(p):
    q=isqrt(3*p*(p+2))
    if q*q!=3*p*(p+2):return
    B=6*p*(p+3);z0=isqrt(B)
    for u in range(max(1,z0-8),z0+9):
        v=F(B,u);z=(u+v)/(2*q);y=(u-v)/2
        if not y:continue
        assert y*y==3*p*((p+2)*z*z-2*(p+3))
        t=F(p+1)*(z-1)/2;Q=(F(-1,p+2),t);C=core(p,Q)
        if C is None or residual(C[1])is None:continue
        J=exact_archive(p,Q)
        J.update(conic_z=str(z),conic_y=str(y),slope=str(t),pell=True)
        return J
    raise AssertionError((p,'unexpected all-degenerate conic parameters'))
def run():
    U=[exact_archive(1,(F(-1,3),F(2,3))),exact_archive(2,(F(-1,4),F(3,2))),atomic(24,F(-1,27))]
    V=[pellarch(p)for p in (1,6,25,96,361,1350,5041)]
    assert all(x['rank']<=11 for x in U+V)
    J=dict(chosen={u['p']:u for u in U+V[1:]},additional_pell_controls=V,scope='rank upper 11 over Q for the isolated crown moment tensor, independently expanded all 216 coefficients, not a rank claim for its physical composition')
    Path('B-E35-CROWN-3-WEIGHTED-11-EXACT.json').write_text(json.dumps(J,indent=2)+'\n')
    print([(X['p'],X['rank'])for X in U+V],flush=True)
if __name__=='__main__':run()
