from fractions import Fraction as Q
from math import factorial,gcd
from itertools import combinations
import json

def b2(e):return Q(2**e)if e>=0 else Q(1,2**(-e))
def binade(x):
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<b2(e):e-=1
    assert b2(e)<=x<b2(e+1)
    return e
def hstep(x,p):return b2(binade(abs(x))-p+1)
def mid(x,p):
    return bool(x and (abs(x)/hstep(x,p)).denominator==2)
def rn(x,p):
    if not x:return Q(0)
    if x<0:return -rn(-x,p)
    h=hstep(x,p);y=x/h;k=int(y);d=y-k
    return (k+int(d>Q(1,2)or(d==Q(1,2)and k%2)))*h
def cmul(u,v):
    a,b=u;c,d=v
    return a*c-b*d,a*d+b*c
def crn(z,p):return tuple(rn(x,p)for x in z)

def test(R,p):
    M=2*factorial(R) # divisible by every prime ≤ R
    assert 2**p>(R+1)*M
    a=1+(((1<<p)-1)//M+1)*M
    mant=[a+i*M for i in range(R)]
    assert all(2**p<q<2**(p+1)-2 for q in mant)
    assert all(gcd(x,y)==1 for x,y in combinations(mant,2))
    # Worst-purpose rivals are chosen *after* p; each ties at its designated candidate.
    ratios=[Q(q+2,q)for q in mant[:-1]]
    for q,r in zip(mant,ratios):assert mid(r*q*b2(-p-1),p)
    q=mant[-1];m=q*b2(-p-1)
    assert mid(m,p) and all(not mid(r*m,p)for r in ratios)
    for r in ratios:
        assert all(not mid(r*m*b2(e),p)for e in (-5,0,3))
    # Mixed phases and pure-imaginary hazards, with the same mantissa isolation.
    Z=[(Q(1),Q(0))]+[(Q(0),r)for r in ratios]+[(Q(1),Q(1)),(Q(3,5),Q(-4,7))]
    t=next(b2(-k)for k in range(p+2,p+70)
           if not mid(b2(-k),p) and all(not any(mid(x,p)for x in cmul(z,(m,b2(-k))))for z in Z[1:]))
    for k in range(p+30,4*p+100):
        eps=b2(-k)
        P=[crn(cmul(z,(m+eps,t)),p)for z in Z]
        N=[crn(cmul(z,(m-eps,t)),p)for z in Z]
        if P[1:]==N[1:]:break
    else:raise AssertionError('other jumps should be avoidable')
    assert P[0][0]-N[0][0]==hstep(m,p) and P[0][1]==N[0][1]
    return dict(cap=R,p=p,chosen_odd_mantissa=str(q),rivals_p_dependent=len(ratios),
                exact_selected_real_lsb_jump=str(P[0][0]-N[0][0]),complex_other_jumps=0)
a=[]
for R in (2,4,8,12,24):
    L=((R+1)*2*factorial(R)).bit_length()
    a.extend(test(R,p) for p in (L,L+5))
print(json.dumps(dict(status='PASS',cases=a),indent=2))
