#!/usr/bin/env python3
"""Exact finite checks for the D793 two-height relaxation and sharp box lower."""
from fractions import Fraction as F
import json
from pathlib import Path
C0=(F(160,9)**27)*(F(240,31)**93)/4**120
threshold=F('4.4569465')
lowerB=threshold**120
e_low=F('1.5396007178')
assert e_low**2<F(64,27)
S_low=F('2.80663')
# Safe input known from D792's exact cubic monotonic/bisection; square root appears nowhere in this certificate.
cubic=lambda v:8*v**3-4*v*v-2*v-3
c0,c1=F('1.0651977173'),F('1.0651977175')
assert cubic(c0)<0<cubic(c1)
assert (c0+F(1,2))**2*(c0*c0+F(1,4))/c1**3>S_low
S_safe=F('2.82')
assert C0*S_safe**62*e_low**31>lowerB

# q-band v∈[.9,.93]. A≥a²+a+qlo; B≥a²+dist([qlo-b²,qhi-a²],0)².
# Every value of (A sqrt(B))/v³ is then at least a stated rational-squared lower bound.
N=10000
qlen=2500
samples=0
for vi in range(9000,9300,5):
    lo,hi=F(vi,N),F(vi+5,N)
    ls,hs=lo**2,hi**2
    for j in range(0,qlen,5):
        q0,q1=F(j,N),F(j+5,N)
        x,y=q0-hs,q1-ls
        d=0 if x<=0<=y else min(abs(x),abs(y))
        alo=ls+lo+q0
        blo=ls+d*d
        assert alo*alo*blo>S_safe**2*hi**6
        samples+=1
# Outside bounded box or on lower branches.
def svec(v):return (v+F(1,2))**2*(v*v+F(1,4))/v**3
def evec(w):return (w*w+F(1,4))**2/w**3
assert (1+F('0.9'))**2*(1+F('0.9')**2)/F('0.9')**2>S_safe**2
assert F(8)>S_safe**2
assert svec(F(2))>S_safe
assert C0*S_low**62*F(2)**31>lowerB
assert C0*S_low**62*evec(F(2))**31>lowerB
assert 1+2*F('.93')+4*F('.93')**2-8*F('.93')**3<0
# Interior convex log-envelope on .93<=v<=2,.5<=w<=2.
a,b=F('1.0206921701'),F('0.9208976482')
D=(a/b+b/a)/2
lam=F(9,40)
derv=lam*(a*a-b*b)/(a*a+b*b)+F(31,60)*(2*a/(a+F(1,2))+2*a*a/(a*a+F(1,4))-3)
derw=-lam*(a*a-b*b)/(a*a+b*b)+F(31,120)*(4*b*b/(b*b+F(1,4))-3)
loss=2*(abs(derv)+abs(derw))
assert 0<=loss<F('0.00000003')
truth_at_ref=C0*D**27*svec(a)**62*evec(b)**31
assert truth_at_ref*(1-loss)**120>lowerB
out=dict(fixed_lambda='9/40',q_v_boxes=samples,strict_plain_lower_bound=str(threshold),
         stationarity_reference=[str(a),str(b)],gradient=[str(derv),str(derw)],
         upper_log_loss=str(loss),log_loss_approx=float(loss),
         scope='All real exact 7-product recursive nodes, positive Frobenius-weighted coefficient pressure, not rank or FP measurements.')
Path('verify-D793-hyperbolic-mixed-pressure-gap.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
