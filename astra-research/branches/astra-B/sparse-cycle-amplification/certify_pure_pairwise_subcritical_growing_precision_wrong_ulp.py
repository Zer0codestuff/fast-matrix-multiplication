#!/usr/bin/env python3
"""Positive exact count certificate with Gaussian Taylor enclosure; no FFT."""
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction as F
import hashlib
import json
import sys
from pathlib import Path

BITS=80
Q=1<<BITS
BUCKET=21                # 168 bits exceed every 161-bit convolution coefficient
D0=32
SCOUT_START=D("0.00000001")       # full W1 tail/CDF/weight enclosure, see certificate
LOW_SPREAD_CUTOFF=256


def atan_inv(k):
    u=D(1)/k
    t=u
    ans=D(0)
    for n in range(120):
        ans+=t/(2*n+1)
        t*=-(u*u)
    return ans


def initial(odd=False):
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
        s0=D(55).sqrt()/192
        s=s0*(1<<(D0//2))
        sd=[(s*s+v0).sqrt(),(s*s+v1).sqrt()]
        R=int(8*max(sd))+5
        mu=D(1)/4 if odd else -D(3)/4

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


def trim(lo,P):
    a=0
    b=len(P)
    while a<b and P[a]==0:a+=1
    while b>a and P[b-1]==0:b-=1
    return lo+a,P[a:b]


def exact_step(lo,P):
    assert sum(P)==Q
    enc=int.from_bytes(b"".join(v.to_bytes(BUCKET,"little") for v in P),"little")
    packed=(enc*enc).to_bytes((2*len(P)-1)*BUCKET,"little")
    base=2*lo
    J=[0]*len(P)
    for j in range(2*len(P)-1):
        vv=int.from_bytes(packed[j*BUCKET:(j+1)*BUCKET],"little")
        k=j+base
        a,r=divmod(k,2)
        out=a+(r and a%2)
        J[out-lo]+=vv
    assert sum(J)==Q*Q
    J=[v//Q for v in J]
    rest=Q-sum(J)
    assert 0<=rest<len(J) and lo<=0<lo+len(J)
    J[-lo]+=rest
    nlo,NP=trim(lo,J)
    # All mass discarded by fixed-point clipping is sent to 0.
    # Each nonzero site loses < 1/Q probability.
    with localcontext() as ctx:
        ctx.prec=80
        ctx.rounding=ROUND_CEILING
        err=D(sum(abs(k) for k in range(lo,lo+len(P))))/Q
    return nlo,NP,err


def phase_l1(lo,P):
    v=[0]*4
    for k,p in enumerate(P,lo):v[k%4]+=p
    return abs(v[0]-v[2])+abs(v[1]-v[3]),v


def f4(k):
    k=abs(k)
    return (0,1,3,7)[k] if k<4 else 4*(k-2)


def main():
    odd='--odd' in sys.argv
    lo,P,init=initial(odd)
    init_digest=hashlib.sha256(json.dumps([lo,P],separators=(',',':')).encode()).hexdigest()
    d=SCOUT_START
    R=[]
    with localcontext() as ctx:
        ctx.prec=80
        ctx.rounding=ROUND_CEILING
        s=D(init["s_start"])
        root_step=None
        for k in range(D0):
            if s>=LOW_SPREAD_CUTOFF and s/D(2).sqrt()<LOW_SPREAD_CUTOFF:
                d+=D(32768)/(D(2500)**3)
                root_step=k
            m,v=phase_l1(lo,P)
            phase=D(m)/Q
            nlo,NP,err=exact_step(lo,P)
            d=min(D(2),1+phase+2*d)*d+err
            R.append(dict(stage=k,spread=str(s),radius=str(d),clip=str(err),mode_l1=str(phase),
                          support_lo=lo,support_hi=lo+len(P)-1,
                          phase_int_counts=v))
            P,lo=NP,nlo
            s/=D(2).sqrt()
        assert root_step is not None
        M4=sum(f4(k)*p for k,p in enumerate(P,lo))
        ftest=D(M4)/(4*Q)
        upper=ftest+d
        assert upper<D("0.0227")<D(1)/44
    data=dict(input=init,initial_vector_sha256=init_digest,entry_stage=root_step,
              stages=R,final_lo=lo,final_counts=P,prob_den=Q,final_f_times_4Q=M4,
              final_test_f=str(ftest),final_radius=str(d),strict_upper=str(upper),threshold="1/44")
    path=Path(__file__).with_suffix('.json')
    if odd:path=path.with_name(path.stem+'_odd.json')
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k not in ['stages','final_counts']},indent=2))


if __name__=='__main__':main()
