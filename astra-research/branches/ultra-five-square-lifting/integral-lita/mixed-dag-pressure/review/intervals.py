"""Outward rational intervals for standalone matrix recursion certificates."""
from fractions import Fraction as Q
from functools import lru_cache
D=2**220

def out(x):
    a,b=map(Q,x);assert a<=b
    return Q(a*D//1,D),Q(-((-b*D)//1),D)

def I(x):return Q(x),Q(x)
def add(a,b):return out((a[0]+b[0],a[1]+b[1]))
def sub(a,b):return out((a[0]-b[1],a[1]-b[0]))
def mul(a,b):
    P=[x*y for x in a for y in b];return out((min(P),max(P)))
def inv(a):
    assert a[0]*a[1]>0
    return out((1/a[1],1/a[0]))

@lru_cache(None)
def log_unit(x):
    assert 1<=x<=2
    z=(x-1)/(x+1);q=z*z;v=z;S=Q(0)
    for i in range(64):
        S+=2*v/(2*i+1);v*=q
    return out((S,S+2*v/(129*(1-q))))

@lru_cache(None)
def log_bounds(a):
    a=Q(a);assert a>0
    if a<1:
        l,h=log_bounds(1/a);return -h,-l
    k=a.numerator.bit_length()-a.denominator.bit_length()
    if a<2**k:k-=1
    return add(mul(I(k),log_unit(Q(2))),log_unit(a/Q(2)**k))

def logi(a):return log_bounds(a[0])[0],log_bounds(a[1])[1]

def exp_positive(x):
    k=0
    while x>1:x/=2;k+=1
    S=I(1);v=I(1)
    for i in range(1,64):
        v=mul(v,I(x/i));S=add(S,v)
    O=out((S[0],S[1]+v[1]*x/(64*(1-x/65))))
    for _ in range(k):O=mul(O,O)
    return O

def exp_point(x):return exp_positive(x) if x>=0 else inv(exp_positive(-x))
def exp_bounds(a):return exp_point(a[0])[0],exp_point(a[1])[1]
def pow_bounds(x,e):return exp_bounds(mul(log_bounds(x),e))
