#!/usr/bin/env python3
"""One fixed no-FMA coefficient program at multiple true p values."""
from fractions import Fraction as F
from random import Random
import json
from verify_masked_actual_rne_digital_torus import rn,p2,Z
from verify_masked_fma_stable_two_calls import bil2

def run():
    rr=Random(2199); result={}; p0=64; b=11; bal=5
    R=3*p2((p0+1)//2+b-2); C=p2(bal)
    for p in (54,58,64,96):
        u=p2(-p); count=0; inexact_coarse=0; max_excess=Z; change=0
        for rep in range(120):
            def draw():
                return rn(F(rr.randrange(-2**(p+3),2**(p+3)+1),2**(p+3)),p)
            def split(x):
                a=rn(rn(R+x,p)-R,p); l=rn(x-a,p); assert a+l==x
                return a,l
            X=[[draw(),draw()] for _ in range(16)]; Y=[[draw(),draw()] for _ in range(16)]
            A=[[split(k) for k in t] for t in X]; B=[[split(k) for k in t] for t in Y]
            a,bv=[t[0][0] for t in A],[t[0][0] for t in B]
            def sum_rn(seq):
                t=Z
                for r in seq: t=rn(t+r,p)
                return t
            U=sum_rn(a); V=sum_rn(bv); sh=rn(U*V,p)
            for i in range(len(a)):
                S=rn(U-a[i],p); W=rn(V-bv[i],p)
                ci,di=A[i][1][0],B[i][1][0]
                ag=rn(S+ci,p); bg=rn(W-di,p)
                parts=[rn(a[i]*W,p),rn(S*bv[i],p),-rn(ci*W,p),rn(S*di,p),rn(ag*bg,p)]
                coarse=rn(sh-sum_rn(parts),p)
                coarse_true=a[i]*bv[i]+ci*di
                inexact_coarse+=int(coarse!=coarse_true)
                cx=sum_rn([bil2([a[1]*C,x/C],[b[0]/C,b[1]*C],p) for a,b,x in zip(A[i],B[i],X[i])])
                y=rn(coarse+cx,p); t=sum(a*b for a,b in zip(X[i],Y[i]))
                max_excess=max(max_excess,(abs(y-t)-u*abs(t))/u)
                change+=int(y!=rn(t,p)); count+=1
        result[p]={"fixed_design_p":p0,"shift_R":str(R),"scale_C":str(C),"outputs":count,
          "inexact_coarse":inexact_coarse,"max_excess_over_u_abs_truth_per_u":float(max_excess),
          "output_diff_from_correct_RNE":change}
    assert all(result[p]["inexact_coarse"]==0 for p in (54,58,64))
    assert result[96]["inexact_coarse"]>0
    print(json.dumps(result,indent=2))
if __name__=="__main__":run()
