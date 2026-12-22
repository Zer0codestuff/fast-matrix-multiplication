#!/usr/bin/env python3
"""Switch after H² or 4H²; exact count continuation into the existing basin."""
from decimal import Decimal as D, localcontext, ROUND_CEILING
import json
from pathlib import Path
from certify_pure_pairwise_subcritical_growing_precision_wrong_ulp import (
    initial,exact_step,phase_l1,f4,Q,D0,LOW_SPREAD_CUTOFF,SCOUT_START)


def certificate(steps_before_switch,more):
    lo,P,init=initial(False)
    d=SCOUT_START
    with localcontext() as ctx:
        ctx.prec=80
        ctx.rounding=ROUND_CEILING
        s=D(init["s_start"])
        for k in range(steps_before_switch):
            if s>=LOW_SPREAD_CUTOFF and s/D(2).sqrt()<LOW_SPREAD_CUTOFF:
                d+=D(32768)/(D(2500)**3)
            phase= D(phase_l1(lo,P)[0])/Q
            lo,P,err=exact_step(lo,P)
            d=min(D(2),1+phase+2*d)*d+err
            s/=D(2).sqrt()
        before=str(d)
        lo+=1
        radius=[]
        for _ in range(more):
            phase=D(phase_l1(lo,P)[0])/Q
            lo,P,err=exact_step(lo,P)
            d=min(D(2),1+phase+2*d)*d+err
            M4=sum(f4(k)*p for k,p in enumerate(P,lo))
            x=D(M4)/(4*Q)+d
            radius.append(dict(estimate=str(D(M4)/(4*Q)),radius=str(d),upper=str(x),
                               maximum_bound=bool(x<D(1)/44)))
        return dict(before=steps_before_switch,after=more,
            activation_H_multiple=2**(steps_before_switch-(D0-6)),
            input_radius=before,stages=radius,pmf=P,lo=lo,d_over_Q=Q)


if __name__=="__main__":
    data=[certificate(k,12) for k in [26,28,30]]
    assert any(v["maximum_bound"] for v in data[0]["stages"])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps([{k:z[k] for k in ["activation_H_multiple","input_radius"]}|{
              "first":next(((i+1,x["upper"]) for i,x in enumerate(z["stages"]) if x["maximum_bound"]),None)}
              for z in data],indent=2))
