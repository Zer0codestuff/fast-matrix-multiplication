#!/usr/bin/env python3
from fractions import Fraction as Q
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'grouped-cross-cycle'))
from p4_exact_critical import cert
from lita_fork_drift import add,sub,mul,pow_bounds,I

def check(s,r,c,b,E,B):
    R=cert(s,r,c,b,*E)
    u,v=map(Q,B)
    assert 0<u<v<Q(E[0])-2
    def p(w):return sub(add(I(r-2*(3*c+b)),mul(I(3*c+b),pow_bounds(2,I(w)))),pow_bounds(s,I(2+w)))
    X,Y=p(u),p(v)
    assert X[0]>0>Y[1]
    aa,ab=((Q(z)-1)/2 for z in E)
    la=(aa-v)/(1-aa);lb=(ab-u)/(1-ab)
    return R|dict(beta=[str(u),str(v)],beta_lo_sign=list(map(str,X)),beta_hi_sign=list(map(str,Y)),
                  transition_ratio=[str(la),str(lb)])
if __name__=="__main__":
    for w in [(30,11874,209,0,("2.75508300705","2.75508300706"),("0.75355489733","0.75355489736")),
              (30,11877,210,0,("2.75514263728","2.75514263731"),("0.75360768456","0.75360768460")),
              (32,14183,240,0,("2.75517989273","2.75517989276"),("0.75374097011","0.75374097015"))]:
        print(json.dumps(check(*w),sort_keys=True),flush=True)
