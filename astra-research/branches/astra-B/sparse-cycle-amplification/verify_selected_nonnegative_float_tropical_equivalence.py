#!/usr/bin/env python3
"""Replay exact q/log labels, uniform threshold probabilities, and shared trials."""
from fractions import Fraction
from pathlib import Path
from random import Random
import json

RNG=Random(89255309)


def q(x):
    m,e=x
    return (64*e+pow(m,64).bit_length()-1) if m else None


def dyadic(m,e):
    return Fraction(m<<e,1) if e>=0 else Fraction(m,1<<-e)


def terms(A,B):
    return [dyadic(a*b,e+f) for (a,e),(b,f) in zip(A,B) if a and b]


def verify_law(terms,J):
    S=sum(terms)
    assert S
    last=[]
    for fac in (Fraction(7,5),Fraction(21,10)):
        Q=Fraction(1)
        for c in terms:
            x=(c*J)/(fac*S)
            pred=(x.numerator+x.denominator-1)//x.denominator-1
            assert 0<=pred<J
            Q*=1-Fraction(pred,J)
        last.append(Q)
    assert last[0]<Fraction(498,1000)
    assert 1-last[1]<Fraction(478,1000)


def fixture(L,R,w,mode):
    A=[[(RNG.randrange(0,511),RNG.randrange(-65,67)) for _ in range(w)] for i in range(L)]
    B=[[(RNG.randrange(0,511),RNG.randrange(-65,67)) for _ in range(w)] for j in range(R)]
    A[0]=[(0,0)]*w
    B[0]=[(0,0)]*w
    if mode=='range':
        A[1]=[(1,-75000),(255,-95000)]+[(0,0)]*(w-2)
        B[1]=[(1,-31),(1,-1)]+[(0,0)]*(w-2)
        A[2]=[(1,87500)]*w
        B[2]=[(1,-87001)]*w
    elif mode=='ties':
        A[1]=[(1,-10001)]*w
        B[1]=[(1,9999)]*w
        A[2]=[(511,512)]+[(0,0)]*(w-1)
        B[2]=[(1,-976)]*w
    G=[(i,j) for i in range(L) for j in range(R) if (13*i+17*j+i*j)%19<11 or i==j]
    T={(i,j):terms(A[i],B[j]) for i,j in G}
    S={e:sum(v) for e,v in T.items()}
    T0=sum(not v for v in S.values())
    J=1<<((1024*w-1).bit_length())
    grid_q=[q((j,-(J.bit_length()-1))) for j in range(1,J+1)]
    for v in T.values():
        if v:
            verify_law(v,J)
    AA=[[q(x) for x in v] for v in A]
    BB=[[q(x) for x in v] for v in B]
    P={e:[] for e in G if S[e]}
    K=721
    per_trial_checks=0
    for _ in range(K):
        Z=[RNG.randrange(J) for k in range(w)]
        gain=[grid_q[x] for x in Z]
        for (i,j) in G:
            t=[a+b-d for a,b,d in zip(AA[i],BB[j],gain) if a is not None and b is not None]
            if not t:
                assert not S[i,j]
            else:
                P[i,j].append(max(t))
            per_trial_checks+=1
    error_exponent_mean=0
    for e,vals in P.items():
        median=sorted(vals)[K//2]
        exp=(median-q((7,-2))+32)//64
        report=dyadic(1,exp)
        truth=S[e]
        assert truth/2<=report<=2*truth
        error_exponent_mean+=exp
    return dict(mode=mode,width=w,outputs=len(G),true_zeros=T0,nonzero_outputs=len(P),exact_probability_controls=len(P),
                shared_trials=K,marked_exact_maxplus_coeffs=per_trial_checks,checksum_sum_returned_exponents=error_exponent_mean)


if __name__=="__main__":
    report=[fixture(8,9,3,'range'),fixture(14,11,7,'random'),fixture(8,11,21,'ties')]
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-NONNEGATIVE-FLOAT-AND-TROPICAL-EQUIVALENCE-REPLAY.json").write_text(result)
    print(result,end="")
