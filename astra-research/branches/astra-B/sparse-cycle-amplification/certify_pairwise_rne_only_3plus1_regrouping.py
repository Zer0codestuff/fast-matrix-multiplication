#!/usr/bin/env python3
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_HALF_EVEN
import hashlib,json
from pathlib import Path
from certify_pure_pairwise_subcritical_growing_precision_wrong_ulp import (
    atan_inv,exact_step,phase_l1,Q,SCOUT_START,LOW_SPREAD_CUTOFF)
D0=34

def initial_triplet():
    with localcontext() as ctx:
        ctx.prec=100
        ctx.rounding=ROUND_HALF_EVEN
        pi=16*atan_inv(5)-4*atan_inv(239)
        phi0=1/(2*pi).sqrt()
        p=D(1)/D(2).sqrt()
        q=1-p
        A=p*p+q*q
        B=2*p*q
        v0=v1=D(0)
        for _ in range(270):
            same=p*p*(v0/2-D(1)/6)+q*q*(v1/2-D(1)/6)
            v0,v1=(same/2+B*((v0+v1)/4+D(1)/12))/p,same/A
        s0=D(165).sqrt()/768
        s=s0*(1<<(D0//2))
        sd=[(s*s+v0).sqrt(),(s*s+v1).sqrt()]
        R=int(8*max(sd))+5
        mu=D(7)/8

        def cdf(x):
            assert abs(x)<9
            a=-(x*x)/2
            t=x
            z=x
            for n in range(1,220):
                t=t*a/n
                z+=t/(2*n+1)
            return D(".5")+phi0*z

        P=[0]*(2*R+1)
        for beta,pb in enumerate([p,q]):
            lb=-R+((-R-beta)%2)
            prev=cdf((D(lb-1)-mu)/sd[beta])
            for k in range(lb,R+1,2):
                new=cdf((D(k+1)-mu)/sd[beta])
                # Flooring the approximate probability need not equal flooring
                # the true one. The explicit clipping enclosure allows one count
                # plus the CDF error on each side.
                P[k+R]=max(0,int(pb*(new-prev)*Q))
                prev=new
        rest=Q-sum(P)
        assert 0<=rest<10**13
        P[R]+=rest
        return -R,P,{"mu":str(mu),"s0":str(s0),"s_start":str(s),"v0":str(v0),"v1":str(v1),
                    "R":R,"missing_initial_weight":rest,
                    "initial_radius":str(SCOUT_START),"cdf_error_bound":"1e-58"}


def f4(k):
    z=abs(k)
    if z<4:return (0,1,3,7)[z]
    if z<=8:return 4*(z-2)
    if z<=16:return 4*z-10
    return 4*(z-3)


def main():
    lo,P,init=initial_triplet()
    ini_hash=hashlib.sha256(json.dumps([lo,P],separators=(',',':')).encode()).hexdigest()
    d=SCOUT_START
    R=[]
    with localcontext() as ctx:
        ctx.prec=80
        ctx.rounding=ROUND_CEILING
        s=D(init["s_start"])
        assert s>2100
        for k in range(D0):
            if s>=LOW_SPREAD_CUTOFF and s/D(2).sqrt()<LOW_SPREAD_CUTOFF:
                d+=D(32768)/(D(2100)**3)
            phase= D(phase_l1(lo,P)[0])/Q
            lo,P,err=exact_step(lo,P)
            d=min(D(2),1+phase+2*d)*d+err
            R.append(dict(stage=k,phase=str(phase),radius=str(d),roundclip=str(err)))
            s/=D(2).sqrt()
        M4=sum(f4(k)*p for k,p in enumerate(P,lo))
        ftest=D(M4)/(4*Q)
        upper=ftest+d
        assert upper<D(".0147")<D(1)/68
    data=dict(input=init,input_sha256=ini_hash,final_lo=lo,final_counts=P,prob_den=Q,
              final_test_f=str(ftest),final_radius=str(d),strict_upper=str(upper),threshold="1/68",stages=R)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+chr(10))
    print(json.dumps({k:v for k,v in data.items() if k not in ["stages"]},indent=2))


if __name__=="__main__":main()
