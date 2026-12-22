#!/usr/bin/env python3
from fractions import Fraction as F
import math,json
from pathlib import Path

B=10**30
def roots(x):
    assert x>=0
    q=math.isqrt(x.numerator*B*B//x.denominator)
    a,b=F(q,B),F(q+1,B)
    assert a*a<=x<b*b
    return a,b

Vs=roots(F(2))
tlo,thi=(Vs[0]-1)/2,(Vs[1]-1)/2
def K(s):
    h=(s-1)**2
    glo=roots((5-2*Vs[1]-h)/(3+2*Vs[1]+h))[0]
    ghi=roots((5-2*Vs[0]-h)/(3+2*Vs[0]+h))[1]
    return h/2-1+tlo+(1+tlo)*glo,h/2-1+thi+(1+thi)*ghi

def tabs(J):
    b=[K(F(2*i,J)) for i in range(J)]
    vb=[sum(p[i] for p in b)/J for i in range(2)]
    q=J//2
    lo=vb[0]+F(1,12)-F(1,12*q*q)-roots(vb[1])[1]/q
    hi=vb[1]+F(1,12)+F(1,6*q*q)+roots(vb[1])[1]/q
    return dict(J=J,certified_nu_bounds=list(map(str,vb)),certified_mse_lower=str(lo),certified_mse_upper=str(hi),mse_upper_f64=float(hi)),hi

def main():
    out=[]
    for J,upper in [(8,F(176,1000)),(16,F(143,1000)),(32,F(129,1000)),(64,F(122,1000))]:
        a,b=tabs(J);assert b<upper<tlo;out.append(a)
    out={"t_lower":str(tlo),"t_upper":str(thi),"bounds":out}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
    for a in out["bounds"]:print(a["J"],a["mse_upper_f64"])
if __name__=="__main__":main()
