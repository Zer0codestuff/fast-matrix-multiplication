#!/usr/bin/env python3
"""Replay clipped lattice midpoint counts, sign certificates, and mantissa-hardness."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json

RNG=Random(565992)


def f(e):
    return Fraction(1<<e) if e>=0 else Fraction(1,1<<-e)


def efloor(x):
    e=x.numerator.bit_length()-x.denominator.bit_length()
    return e if x>=f(e) else e-1


def rn(x,p):
    if not x:
        return x
    sig=-1 if x<0 else 1
    x=abs(x)
    g=f(efloor(x)-p+1)
    y=x/g
    a,b=divmod(y.numerator,y.denominator)
    return sig*(a+int(2*b>y.denominator or (2*b==y.denominator and a%2)))*g


def actual_mid(z,p,t,H):
    if abs(z)<=Fraction(2,H):
        return True
    er=efloor(abs(z))
    sgn=-1 if z<0 else 1
    delta=f(-p-t-1)
    for j in (er-1,er,er+1):
        gap=f(j)/H
        Z=sgn*z/gap
        e=Z.numerator//Z.denominator
        for a in (e-1,e,e+1):
            bound=Fraction(2*a+1,2)*gap
            if f(j)<=bound<f(j+1) and abs(abs(z)-bound)<=delta:
                return True
    return False


def clipped_lattice():
    out=Counter()
    for p,t in [(3,2),(4,6),(5,5),(6,3),(7,8),(8,9)]:
        H=1<<(p-1)
        delta=f(-p-t-1)
        for R,sgn in [(Fraction(0),1),(-Fraction(1),1),(Fraction(1),-1),
                      (Fraction(3,2)+f(-64),-1),(-Fraction(5,2)+f(-87),1),
                      (Fraction(71001,1024),1)]:
            for Y in range(H,2*H):
                block=[R+Fraction(sgn*X*Y,H*H) for X in range(H,2*H)]
                low=sum(abs(z)<=Fraction(2,H) for z in block)
                assert low<=5
                q=sum(actual_mid(z,p,t,H) for z in block)
                out['actual_midpoint_or_low_hits']+=q
                out['exact_XY_inputs']+=H
                if any(z==0 for z in block):
                    out['exact_cancellation_cases']+=1
                included=low
                for j in range(-(p-1),8):
                    lo,hi=f(j)-delta,f(j+1)+delta
                    n=H*f(j)
                    assert n.denominator==1
                    N=int(n)
                    g=min(Y&-Y,N)
                    D=N//g
                    eta=delta/f(j)*H
                    for sig in (-1,1):
                        ix=[i for i,z in enumerate(block) if lo<=sig*z<=hi]
                        if ix:
                            assert ix==list(range(ix[0],ix[-1]+1))
                            assert len(ix)<=3*N+2
                        good=0
                        for i in ix:
                            z=block[i]/f(j)*H
                            err=abs(Fraction(z.numerator%z.denominator,z.denominator)-Fraction(1,2))
                            good+=err<=eta
                        assert good<=((len(ix)+D-1)//D)*(2*eta*D+2)
                        included+=good
                        out['clipped_tests']+=1
                        out['clipped_phase_hits']+=good
                assert q<=included
    return dict(out)


def mantissa_hardness():
    out=Counter()
    for w in (3,7,21):
        p,M=12,117
        H=1<<(p-1)
        sentinel=4*M+1
        H0=sentinel
        g=(w-1).bit_length()+5
        for fixture in range(75):
            A=[sentinel if RNG.randrange(3)==0 else RNG.randint(-M,M) for _ in range(w)]
            B=[sentinel if RNG.randrange(3)==0 else RNG.randint(-M,M) for _ in range(w)]
            best=min(a+b for a,b in zip(A,B))
            target=best if best<=2*M else None
            if target is None:
                out['all_paths_use_sentinel']+=1
            for turn in range(9):
                XX=[Fraction(RNG.randrange(H,2*H),H)*f(-g*(a+H0+1)+2) for a in A]
                YY=[Fraction(RNG.randrange(H,2*H),H)*f(-g*(b+H0)-1) for b in B]
                assert max(XX+YY)<=1 and min(XX+YY)>0
                S=sum((x*y for x,y in zip(XX,YY)),Fraction(0))
                for z in (S/2,2*S,rn(S,p)):
                    h=efloor(z)//g
                    m=-h-2*H0-1
                    assert (m if m<=2*M else None)==target
                    out['mantissa_noise_minplus_decodes']+=1
    return dict(out)


def signed_window():
    out=Counter()
    for case in range(200):
        p,t,w=8,10,7
        H=1<<(p-1)
        L=p+t+(w*p*p-1).bit_length()+2
        B=L+1
        X=[(RNG.choice([-1,1]), RNG.randrange(H,2*H),RNG.randrange(-85,55)) for _ in range(w)]
        Y=[(RNG.choice([-1,1]), RNG.randrange(H,2*H),RNG.randrange(-85,55)) for _ in range(w)]
        if case<20:
            # two dominant lanes cancel exactly; the classifier must not silently round at that scale
            X[0]=(1,H,2100)
            X[1]=(-1,H,2100)
            Y[0]=Y[1]=(1,H,50)
        D=max(u+v+2*(p-1) for (_,_,u),(_,_,v) in zip(X,Y))
        exact=sum((sgn*s2*m*n*f(u+v) for (sgn,m,u),(s2,n,v) in zip(X,Y)),Fraction(0))
        head=Fraction(0)
        profiles={}
        for (s,m,u),(s2,n,v) in zip(X,Y):
            for r,k in product(range(p),repeat=2):
                if not(m>>r&1 and n>>k&1):
                    continue
                tag=(s,s2,r,k,(u+r)%B,(v+k)%B)
                d=u+r+v+k
                a,c=profiles.get(tag,(d,0))
                profiles[tag]=(a,c+1) if d==a else (d,1) if d>a else (a,c)
        for (s,s2,*_), (d,c) in profiles.items():
            if d>=D-L:
                head+=s*s2*c*f(d)
        tail=w*p*p*f(D-L-1)
        low,high=head-tail,head+tail
        assert low<=exact<=high and high-low<=f(D-p-t-2)
        if rn(low,p)==rn(high,p):
            assert rn(low,p)==rn(exact,p)
            out['certified_signed']+=1
        else:
            out['signed_fallback']+=1
    return dict(out)


if __name__=="__main__":
    report=dict(lattice=clipped_lattice(),mantissa_noise=mantissa_hardness(),signed_window=signed_window())
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-RELATIVE-MANTISSA-SMOOTHING-APSP-AND-MIDPOINTS-REPLAY.json").write_text(result)
    print(result,end="")
