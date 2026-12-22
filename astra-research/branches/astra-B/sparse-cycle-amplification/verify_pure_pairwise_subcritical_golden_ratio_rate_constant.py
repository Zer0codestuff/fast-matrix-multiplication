#!/usr/bin/env python3
"""Exact transition-gap census and stable-log Fibonacci-scale diagnostics."""
from collections import Counter
import itertools,json
from math import exp,log,sqrt
from pathlib import Path
from verify_pure_pairwise_subcritical_golden_ratio_defects import energy,qphi_sign,q
from fractions import Fraction as F


def census():
    cnt=Counter()
    for x,y in itertools.product(range(-18,19),repeat=2):
        z=q(F(x),F(y),128,False)
        if z==0:continue
        a,b=energy(F(x));c,d=energy(F(y));u,v=energy(z)
        sign=qphi_sign(a+c-v,b+d-u-v)
        assert sign>=0
        if sign==0:
            s=1 if z>0 else -1
            shape=tuple(sorted([s*x,s*y]))+(int(s*z),)
            cnt[shape]+=1
    assert set(cnt)=={(0,2,1),(0,3,2),(1,2,2)}
    return {str(k):v for k,v in sorted(cnt.items())}


def ls(a,b):
    if a==float("-inf"):return b
    if b==float("-inf"):return a
    z=max(a,b)
    return z+log(1+exp(-abs(a-b))) if abs(a-b)<100 else z


def logstep(P):
    Q={}
    for x,a in P.items():
        for y,b in P.items():
            z=int(q(F(x),F(y),128,False))
            Q[z]=ls(Q.get(z,float("-inf")),a+b)
    return Q


def diagnostic(odd):
    p=Path(__file__).with_name("verify_pure_pairwise_subcritical_golden_ratio_defects.json")
    v=json.loads(p.read_text())["seeds"][int(odd)]
    vals={int(k):a/v["den"] for k,a in v["count_weights"].items() if int(k)!=0}
    vals[0]=1-sum(vals.values())
    P={k:log(a) for k,a in vals.items()}
    phi=(1+sqrt(5))/2
    z=[]
    for j in range(49):
        if j in [0,4,8,12,16,24,32,40,48]:
            t=float("-inf")
            for k,a in P.items():
                if k:t=ls(t,a)
            e=lambda k:float(abs(k) if abs(k)<=1 else abs(k)-2+phi)
            m=min(-a/e(k) for k,a in P.items() if k)
            z.append(dict(j=j,negative_log_rate=-t/phi**j,energy_min_rate=m/phi**j))
        P=logstep(P)
    assert max(r["negative_log_rate"] for r in z[-2:])-min(r["negative_log_rate"] for r in z[-2:])<1e-5
    return dict(odd=odd,source="three-atom toy from resolved stage-26 weights, not actual critical law",rows=z)


if __name__=="__main__":
    data=dict(equality_cases=census(),toy_law=[diagnostic(False),diagnostic(True)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(data,indent=2))
