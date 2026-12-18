"""Exact certificate/audit: a cubic obstruction for sign-equivariant MM rank."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from random import Random
import json


def rank(xs):
    p={}
    for x in xs:
        while x:
            j=x.bit_length()-1
            if j in p:x^=p[j]
            else:p[j]=x;break
    return len(p)


def cap(d,a,b,c):
    if a^b^c:return Fraction(0)
    if a==b==c==0:return Fraction((d+1)*d*(d-1))
    if not(a and b and c):return Fraction(d*((d+2)**2//4))
    return Fraction((d+3)**3,16)


def triangle_check(g,d):
    hist=Counter((g[i]^g[j],g[j]^g[k],g[k]^g[i]) for i,j,k in permutations(range(len(g)),3))
    out=[0,0,0];ratio=[Fraction(0)]*3
    for (a,b,c),n in hist.items():
        assert n<=cap(d,a,b,c)
        z=0 if a==b==c==0 else 1 if not(a and b and c) else 2
        out[z]+=1;ratio[z]=max(ratio[z],Fraction(n,1<<d))
    return sum(out),ratio


def small_checks():
    rng=Random(6208)
    models=0;cells=0;r=[Fraction(0)]*3
    for n in range(3,10):
        for d in range(n):
            k=n-1-d
            for _ in range(90):
                g=[0]+[1<<i for i in range(k)]+[rng.randrange(1<<k) for i in range(d)]
                rng.shuffle(g)
                reference=g[0];g=[x^reference for x in g]
                assert rank(g)==k
                t,qq=triangle_check(g,d)
                cells+=t;models+=1
                r=[max(a,b) for a,b in zip(r,qq)]
    return dict(models=models,nonempty_character_cases=cells,largest_case_ratios=[str(x) for x in r])


def certificate():
    # C0 decreases after d=5; C1 is dominated by the polynomial with
    # obvious decreasing consecutive ratios after d=4; C2 after d=1.
    box=[[],[],[]]
    for d in range(15):
        for k,t in enumerate(((0,0,0),(0,1,1),(1,2,3))):
            box[k].append(cap(d,*t)/2**d)
    assert [max(x) for x in box]==[Fraction(15,4),Fraction(9,4),Fraction(2)]
    assert Fraction((4+1)*(4+3)**2,2*4*(4+2)**2)<1
    assert Fraction((1+4)**3,2*(1+3)**3)<1
    for c in range(5,21):
        M=max(cap(c+e,*t)/2**e for e in range(40) for t in ((0,0,0),(0,1,1),(1,2,3)))
        assert M==c**3-c
    return dict(max_support_to_orbit_ratio=['15/4','9/4','2'],
                codimension_caps=[str(Fraction(15,4)*(1<<c)) if c<=5 else str(c**3-c) for c in range(13)],
                rank_lower_coefficient='4/15',case_by_d=[[str(x) for x in r] for r in box])


if __name__=='__main__':
    print(json.dumps({'arithmetic_certificate':certificate(),'finite_label_audit':small_checks()},indent=2))
