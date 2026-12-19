#!/usr/bin/env python3
"""Replay an all-strict spectral pass with a universal catalytic obstruction."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json
from catalyst_spectrum import S,T,C,mu,kr,differ,stops,layers

TOP_S=((2,48,3),)
TOP_T=((3,32,2),)
PS=S+TOP_S
PT=T+TOP_T


def ext(P,profile):
    candidate=[]
    for i,(a,b,c) in enumerate(P):
        for h,(u,v) in enumerate(profile):
            t=F(c*v,b*u)
            candidate.append((t,i,h,a*b*u,a*c*v))
    return sorted(candidate)


def run():
    assert mu(TOP_S)==mu(TOP_T)=={F(16):6}
    assert F(TOP_S[0][1],TOP_T[0][1])==F(3,2)
    assert {x:w for x,w in differ(PS,PT).items() if w}==differ(S,T)
    assert min(stops(differ(kr(PS,C),kr(PT,C))).values())>=0
    count=grades=0
    for u,v in product(range(1,10),repeat=2):
        for L in layers(u,v):
            H=[(sum(a for a,b in L if F(b,a)==t),sum(b for a,b in L if F(b,a)==t))
               for t in sorted({F(b,a)for a,b in L})]
            assert all(a and b for a,b in H)
            A=ext(PS,H);B=ext(PT,H);assert A[0][0]==B[0][0]
            Q=[z for z in A if z[0]==A[0][0]];R=[z for z in B if z[0]==B[0][0]]
            assert len(Q)==len(R)==1
            assert Q[0][1]==len(PS)-1 and R[0][1]==len(PT)-1
            assert Q[0][2]==R[0][2]==0 and Q[0][3:]==R[0][3:]
            count+=1;grades+=len(A)+len(B)
    OL=[sum(a*b for a,b,c in PS),sum(a*c for a,b,c in PS),sum(b*c for a,b,c in PS)]
    OR=[sum(a*b for a,b,c in PT),sum(a*c for a,b,c in PT),sum(b*c for a,b,c in PT)]
    assert OL[:2]==OR[:2] and OL[2]>OR[2]
    U=((3,16,1),(1,32,2));V=((1,16,1),(2,32,2))
    dims=lambda W:[sum(a*b for a,b,c in W),sum(a*c for a,b,c in W),sum(b*c for a,b,c in W)]
    assert dims(U)==dims(V)==[80,5,80] and mu(U)==mu(V)=={F(16):5} and set(U)!=set(V)
    assert mu(T+U)==mu(T+V) and dims(T+U)==dims(T+V)
    return dict(source=PS,target=PT,source_outside_and_middle=OL,target_outside_and_middle=OR,
                strict_moment_hinge_laurent_polynomial="4(1-x+x^2)",
                spectral_catalyst=C,exact_catalyst_exists=False,border_catalyst_exists=False,
                forced_extreme_width_ratio=[3,2],
                indistinguishable_instances=dict(source=S+U,yes_target=T+U,no_target=T+V,
                    same_target_dimensions=dims(T+U),extreme_packet_dimensions=dims(U)),
                finite_canonical_profiles=count,combined_grade_entries_checked=grades)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
