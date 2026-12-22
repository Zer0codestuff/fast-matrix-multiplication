#!/usr/bin/env python3
from collections import Counter
import json
from fractions import Fraction as Q

def mul(a,b):
    if b.bit_count()>a.bit_count(): a,b=b,a
    z=0
    while b:
        j=(b&-b).bit_length()-1
        z^=a<<j
        b&=b-1
    return z

def remain(a,f):
    while a.bit_length()>=f.bit_length():
        a^=f<<(a.bit_length()-f.bit_length())
    return a

def gcd(a,b):
    while b: a,b=b,remain(a,b)
    return a

def det_path(d):
    # Independent endpoint-first characteristic determinant: initial x+1,
    # then all diagonals x and both neighbor entries 1.
    a,b=1,3
    for _ in range(1,d):
        a,b=b,(b<<1)^a
    return b

def cheb_fold(d):
    # Entrywise integer recurrence for P_j(T). Verify exact 0/1 before mod 2.
    old=None; cur=[[int(i==j) for j in range(d)] for i in range(d)]
    count=0
    for k in range(d):
        assert all(x in (0,1) for row in cur for x in row)
        count+=d*d
        if k+1==d: break
        new=[[(cur[i-1][j] if i>0 else 0)+(cur[i+1][j] if i+1<d else cur[i][j])
              -(0 if old is None else old[i][j]) for j in range(d)] for i in range(d)]
        old,cur=cur,new
    return count

def irred_3power(f,d):
    a=2; a_at_div=None
    for j in range(1,d+1):
        a=remain(mul(a,a),f)
        if j==d//3: a_at_div=a
    return a==remain(2,f) and (d==1 or gcd(f,a_at_div^2)==1)

def ratio(d):
    t=(d-1).bit_length()
    return Q(3)-Q(t,d)-Q(2,2**t)

Nfactor=0; Ncoef=0; List=[]
f=2; factorprod=1
for k in range(1,11):
    d=(3**k-1)//2
    degree=3**(k-1)
    ff=f^1
    assert ff.bit_length()-1==degree
    if k<=7:
        assert irred_3power(ff,degree)
        Nfactor+=1
    factorprod=mul(factorprod,ff)
    assert factorprod==det_path(d)
    f=mul(f,mul(f,f))^f
    if k<=5:
        Ncoef+=cheb_fold(d)
    degrees=[3**j for j in range(k)]
    cur={1:1}
    base_ratio=sum(Q(e)*ratio(e) for e in degrees)/d
    assert base_ratio>=3-Q(k*(k+1),d)
    lower=Q(0)
    for h in range(1,26):
        nextcur=Counter()
        for a,v in cur.items():
            for e in degrees:
                nextcur[max(a,e)]+=v*min(a,e)
        cur=nextcur
        assert sum(a*v for a,v in cur.items())==d**h
        for e,v in cur.items():
            tmp=sum(j for j in degrees if j<=e)
            assert e*v==tmp**h-(tmp-e)**h
        new_lower=sum(a*v*ratio(a) for a,v in cur.items())/d**h
        assert new_lower>=lower
        assert new_lower>=base_ratio
        lower=new_lower
    List.append(dict(k=k,d=d,base_ratio=str(base_ratio),base_decimal=round(float(base_ratio),12),
                     h25_decimal=round(float(lower),12),limit_decimal=round(float(ratio(degree)),12)))
print(json.dumps(dict(status='PASS',factor_products=len(List),exact_irreducible_checks=Nfactor,
                      integer_0_1_entries=Ncoef,exact_power_product_checks=25*len(List),rows=List),indent=2))
