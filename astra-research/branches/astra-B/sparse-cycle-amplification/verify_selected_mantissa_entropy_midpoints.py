#!/usr/bin/env python3
"""Replay sharp entropy obstructions and exact nonuniform atom/gcd bounds."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json

from verify_selected_relative_mantissa_smoothing import actual_mid, rn

RNG=Random(170879)


def sharp():
    out=[]
    for r in range(4,11):
        p=2*r+1
        H=1<<(p-1)
        K=1<<(r-3)
        seen=Counter()
        for a,b in product(range(K),repeat=2):
            X=H+(a<<r); Y=H+(b<<r)
            S=Fraction(X*Y,H*H)+Fraction(1,2*H)
            D=S*H
            assert 1<=S<2 and D.denominator==2 and D.numerator%2==1
            q=rn(S,p)
            assert abs(q-S)==Fraction(1,2*H) and (q*H).denominator==1 and int(q*H)%2==0
            seen['ties']+=1
            seen['upward_tie']+=q>S
        out.append(dict(p=p,entropy_sum=p-7,**seen))
    return out


def narrow():
    out=Counter()
    for p,t,bx,by in [(17,5,4,5),(21,3,7,8),(13,4,3,3)]:
        H=1<<(p-1)
        A,B=1<<bx,1<<by
        delta=Fraction(1,1<<(p+t+1))
        assert Fraction(A*B,H*H)<=delta
        for a,b in product(range(A),range(B)):
            S=Fraction((H+a)*(H+b),H*H)+Fraction(1,2*H)
            intended=1+Fraction(a+b,H)+Fraction(1,2*H)
            assert 1<=S<2 and 0<=S-intended<=delta
            out['near_midpoints']+=1
            out['strictly_above_their_midpoint']+=S>intended
    return dict(out)


def nonuniform():
    out=Counter()
    for p in (4,5,6,7):
        H=1<<(p-1)
        for t in (2,4,7):
            A=RNG.sample(list(range(H,2*H)),H//2)
            B=RNG.sample(list(range(H,2*H)),H//4)
            AW=[RNG.randint(1,4) for a in A]
            BW=[RNG.randint(1,4) for b in B]
            Ka=Fraction(sum(AW),max(AW))
            Kb=Fraction(sum(BW),max(BW))
            if Ka<Kb:
                A,B,AW,BW,Ka,Kb=B,A,BW,AW,Kb,Ka
            for j in range(-(p-1),5):
                N=int(H*(Fraction(1,1<<-j) if j<0 else 1<<j))
                avg=Fraction(sum(c*min(b&-b,N) for b,c in zip(B,BW)),sum(BW))
                assert avg<=1+Fraction((p-1)*H,2)/Kb
                out['gcd_bound_controls']+=1
            for R,sig in [(Fraction(0),1),(-Fraction(1,7),1),(-Fraction(29,17),1),(Fraction(1),-1)]:
                # The analytic conditioning permits arbitrary offsets, stronger than dyadic alone.
                hits=0
                for a,i in zip(A,AW):
                    for b,j in zip(B,BW):
                        hits+=i*j*actual_mid(R+sig*Fraction(a*b,H*H),p,t,H)
                        out['nonuniform_scalar_cases']+=1
                bound=Fraction(H,1)/Ka/(1<<t)+p*Fraction(H,1)/Ka/Kb
                assert Fraction(hits,sum(AW)*sum(BW))<=10*(p+5)*bound
                out['weighted_laws']+=1
    return dict(out)


if __name__=="__main__":
    report=dict(sharp=sharp(),narrow=narrow(),nonuniform=nonuniform())
    out=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-MANTISSA-ENTROPY-MIDPOINT-THRESHOLD-REPLAY.json").write_text(out)
    print(out,end="")
