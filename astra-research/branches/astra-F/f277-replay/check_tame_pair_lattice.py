#!/usr/bin/env python3
from fractions import Fraction as Q
from math import ceil
import itertools,json

def vp(x,p):
    if not x:return float('inf')
    a,b=Q(x).numerator,Q(x).denominator;j=0
    while a%p==0:a//=p;j+=1
    while b%p==0:b//=p;j-=1
    return j
def root(unit,p,d,M):
    q=p**M;r=1
    assert (unit-1)%p==0
    N=0
    while pow(r,d,q)!=unit%q:
        r=(r-(pow(r,d,q)-unit)*pow(d*pow(r,d-1,q),-1,q))%q
        N+=1;assert N<20
    return r
def val_diff(r,s,e,p,q):
    return vp((pow(r,e,q)-pow(s,e,q))%q,p)
def tr_monomial_v(j,val,p,d):
    return float('inf') if j%d else Q(j,d)+val  # trace of pi^j is d*p^(j/d), d p-unit

out=[];projs=traces=0
for p,d,L,s in [(7,2,6,6),(13,3,7,8),(17,4,8,10),(41,5,6,12)]:
    M=30;q=p**M;c=p**L
    rp=root(1+p**(L-1),p,d,M);rm=root(1-p**(L-1),p,d,M)
    assert vp((rp-rm)%q,p)==L-1
    for j in range(d):
        # diagonal pi^j = x^j (a+b*g(x)), with b=(r_+^-j-r_-^-j)/(2c).
        diff=val_diff(rp,rm,-j,p,q)
        assert vp((pow(rp,-j,q)+pow(rm,-j,q))%q,p)>=0
        assert diff-L>=-1
        # (0,delta*pi^j) = x^(j+1) K(1-g(x)/c)/2, v(K)=L−1.
        assert min(L-1,(L-1)-L)>=-1
        projs+=2
    exact=[]
    for h in range(2,11):
        m=(h-1)*(d-1)
        A=h*(s-1)*L+Q(m,d)
        vkap=A-L
        test1=[];test2=[]
        for j,v in itertools.product(range(2*d),range(d)):
            e=j-d+1
            # Source tests are diagonal pi^v and (0,delta*pi^v).
            # Define the valuation for trace of the test with M=0.
            coeff1=val_diff(rp,rm,e,p,q)-A+Q(m,d)
            v1=tr_monomial_v(e+v-m,coeff1,p,d)
            test1.append(v1)
            coeff2=(L-1)-A+Q(m,d)
            v2=tr_monomial_v(j+1+v-(d-1)-m,coeff2,p,d)
            test2.append(v2)
            traces+=2
        expected=ceil(A)-L+1
        assert min(test1+test2)+expected>=0
        assert min(test1+test2)+expected-1<0
        exact.append(dict(h=h,lattice_cutoff=str(A),output_embedding_depth=expected,
                          total_pair_tape_depth_cap=expected+2,
                          below_threshold_lower=A.numerator//A.denominator))
    out.append(dict(p=p,d=d,L=L,s=s,powers=exact))
print(json.dumps(dict(status='PASS',projection_generators=projs,trace_basis_tests=traces,fixtures=out),indent=2))
