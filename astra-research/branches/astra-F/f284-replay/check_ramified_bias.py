"""Exact ramified generator/valuation and occupancy-bias checks."""
from fractions import Fraction as F
from pathlib import Path
from math import ceil
import itertools as it
import json
import random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f282-replay'))
from check_projective_depth import balanced, collision, hom_filter, power, vp, scale, mul, rem


def valuation(x,p,e):
    return min((vp(a,p)+F(i,e) for i,a in enumerate(x) if a),default=float('inf'))


def rank(cols):
    A=[list(map(F,row)) for row in cols]
    r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]
        v=A[r][j]
        A[r]=[a/v for a in A[r]]
        for k in range(r+1,len(A)):
            if (v:=A[k][j]):
                A[k]=[x-v*y for x,y in zip(A[k],A[r])]
        r+=1
    return r


def pi_power(r,p,e):
    div,j=divmod(r,e)
    return [F(0)]*j+[F(p)**div]


def H(p,n):
    if n==0:return 0
    z,s=0,1
    while s<n:
        z+=(n+s-1)//s-1
        s*=p
    return z


def check(p,e,j,twist,points):
    f=[-p]+[0]*(e-1)+[1]
    t=pi_power(j,p,e)
    if twist:t=rem(mul(t,[1,1]),f)
    if rank([rem(power(t,i,f),f) for i in range(e)])!=e:
        return None
    theta=F(j,e)
    assert valuation(t,p,e)==theta
    de=collision(points,p)
    special=[a%p==0 for a,b in points]
    s0=sum(special)
    ru=2*e+3
    rv=-e+7
    qa,qb=F(ru,e),F(rv,e)
    a,b=pi_power(ru,p,e),pi_power(rv,p,e)
    out_scale=pi_power(-ru-rv,p,e)
    obs=[]
    for i,pt in enumerate(points):
        C=hom_filter(points,i,t,f)
        assert valuation(C,p,e)==theta*(s0-special[i])-de[i]
        ell=0 if special[i] else e-1
        raw=power(t,ell,f)
        ma=ceil(qa-ell*theta)
        mb=ceil(qb-ell*theta)
        x=scale(rem(mul(pi_power(-ru,p,e),raw),f),F(p)**ma)
        y=scale(rem(mul(pi_power(-rv,p,e),raw),f),F(p)**mb)
        assert valuation(x,p,e)>=0 and valuation(y,p,e)>=0
        assert rem(mul(a,x),f)==scale(raw,F(p)**ma)
        assert rem(mul(b,y),f)==scale(raw,F(p)**mb)
        A,B=pt
        mon=A**ell*B**(e-1-ell)
        assert vp(mon,p)==0
        value=scale(rem(mul(out_scale,C),f),F(p)**(ma+mb)*mon*mon)
        v=valuation(value,p,e)
        assert v==theta*(s0-special[i])-de[i]+ma+mb-qa-qb
        obs.append(-v)
    return len(obs)


def main():
    alg=nodes=noncoprime=0
    for p,e in [(2,3),(2,6),(3,4),(3,6),(3,9),(5,8),(7,10),(7,12)]:
        m=2*e-1
        points=[balanced(p,m), [(p*i,1) for i in range(m)],
                [(i+1,1) for i in range(m-1)]+[(1,0)]]
        for j,twist in it.product(range(1,e),[False,True]):
            for pp in points:
                n=check(p,e,j,twist,pp)
                if n:
                    alg+=1
                    nodes+=n
                    noncoprime+=__import__('math').gcd(j,e)>1
    assert noncoprime
    rng=random.Random(284)
    oc=0
    for p,e in it.product([2,3,5,7,11,13],range(2,70)):
        m=2*e-1
        k=F(p,p-1)
        for jj in (1,max(1,e//2),e-1):
            t=F(jj,e)
            c,d=k-t,k/p+t
            assert c*d/(c+d)>=F(p,p*p-1)
            for x0 in [0,m,rng.randrange(m+1)]:
                x=F(x0,m)
                assert max(c*x,d*(1-x))>=c*d/(c+d)
                out=ceil(F(m-x0,p))
                low=max(H(p,x0)-t*(x0-1)-2 if x0 else -10000,
                        H(p,out)+t*(m-1-x0)-2 if out else -10000)
                assert low>=F(p,p*p-1)*m-(m.bit_length()+4)
                oc+=1
    print(json.dumps({'status':'PASS','algebra_tapes':alg,'actual_slots':nodes,
                      'noncoprime_generator_tapes':noncoprime,
                      'occupancy_profiles':oc},indent=2))

if __name__=='__main__':main()
