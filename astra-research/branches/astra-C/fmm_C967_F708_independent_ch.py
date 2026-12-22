from math import comb, factorial
from fractions import Fraction
from itertools import product

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def primes(n):
    z=2
    while z*z<=n:
        if n%z==0:
            e=0
            while n%z==0:n//=z;e+=1
            yield z,e
        z+=1
    if n>1:yield n,1

def indec(q,k,d):
    # Independent alternating generating function log prod_i(1+z exp(-x_i)).
    # Newton p_d = (-1)^(d-1) d c_d modulo decomposables.
    return Fraction(-sum((-1)**(h-1)*h**(d-1)*C(q,k-h) for h in range(1,k+1)),factorial(d-1))
def gam(q,p,s,j):
    return (-1)**j*((p+1)*C(q-j,s-j)-q*C(q-j-1,p))
def check(p,s,d,l,e,wide=False):
    q=p+s+1; L=q-d; prime_power=l**e
    assert gam(q,p,s,0)==0
    assert all(gam(q,p,s,j)%prime_power==0 for j in range(1,d))
    assert gam(q,p,s,d)%l!=0
    assert all(C(L,p-i)%prime_power==0 for i in range(d))
    B=(p+1)*indec(q,s,d)-q*sum((-1)**(p-j)*indec(q,q-j,d) for j in range(p+1))
    assert B.denominator%l
    assert (B.numerator-gam(q,p,s,d)*B.denominator)%prime_power==0
    if wide: print('fixture',p,s,d,l,e,'indec',B,'mod',prime_power,'=',B.numerator*pow(B.denominator,-1,prime_power)%prime_power)

count=0
for d in range(2,9):
    for p,s in product(range(d+1,60),repeat=2):
        L=p+s+1-d
        for l,e in primes(L):
            if l<=max(d,2**(d-1)) or p%l<d or s%l<=d or C(L-1,p)%l==0: continue
            check(p,s,d,l,e)
            count+=1
for p,l,e in ((7,11,1),(10,17,1),(62,11,2)):
    d,s=4,p
    check(p,s,d,l,e,True)
print(count,'qualifying rectangular (p,s,d,l) between 2 and 59; all checks passed')
