#!/usr/bin/env python3
"""Exact audit for ordered parity table adaptive nearest modes."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
import json
from pathlib import Path

# mode=(absolute direction, prescribed parity sign), exactly one coordinate nonzero
modes=((-1,0),(1,0),(0,-1),(0,1))
tables=list(product(modes,repeat=2))


def update(A,B,table):
    q,d,V=A
    r,e,U=B
    a,b=(1-q)*r,q*(1-r)
    vals=(-q*d+(1-r)*e,(1-q)*d-r*e)
    ps=(a,b)
    M=sum(t*z[0] for t,z in zip(ps,table))/2
    x=sum(t*z[1] for t,z in zip(ps,table))/2
    c=sum(t*z[1]*u for t,z,u in zip(ps,table,vals))/4-M*x
    v=(V+U)/4+(a+b)/4-M*M+sum(t*z[0]*u for t,z,u in zip(ps,table,vals))/2
    q1=F(1,2)+x
    return q1,F(0) if q1 in (0,1) else c/(q1*(1-q1)),v


def floor(seed,h):
    q,d,V=seed
    return F(1,8)+(V-F(1,8))/2**h-abs(1-2*q)**4/2**(h+3)


def cert(S,seed,h):
    q,d,v=S
    W=v-q*(1-q)*d*d
    assert abs(d)<=F(1,8)
    assert W>=floor(seed,h)+abs(1-2*q)**2/4, (S,seed,h)
    return W


def exhaustive():
    out=[]
    for q in (F(0),F(1,8),F(1,2),F(5,8),F(1)):
        seed=q,F(0),F(0)
        A={seed}
        rows=[]
        for h in range(1,3):
            P={update(i,j,t) for i in A for j in A for t in tables}
            for S in P: cert(S,seed,h)
            assert min(z[2] for z in P)==floor(seed,h)
            rows.append((h,len(P)))
            A=P
        out.append(dict(q=str(q),state_counts=rows))
    return out


def bernstein():
    c=[16,-8,-143,303,-192,32]
    result=[]
    for l,u in ((F(0),F(1,2)),(F(1,2),F(1))):
        d=[sum(F(c[j])*comb(j,k)*l**(j-k)*(u-l)**k for j in range(k,6)) for k in range(6)]
        B=[sum(d[k]*F(comb(i,k),comb(5,k)) for k in range(i+1)) for i in range(6)]
        assert min(B)>0
        result.append(list(map(str,B)))
    for i in range(257):
        t=F(i,256)
        assert t*t*(1-t)<=F(1,8)*(1+t-t*t+t**3)
    return result


def full():
    rng=Random(51349671)
    local=moments=0
    def tree(k,seed):
        nonlocal local,moments
        if k==0:
            den=seed[0].denominator
            num=seed[0].numerator
            return Counter({(0,0):den-num,(0,1):num}),seed
        A,a=tree(k-1,seed)
        B,b=tree(k-1,seed)
        up=rng.choice(tables)
        P=Counter()
        for (u,p),i in A.items():
            for (v,q),j in B.items():
                if p==q:
                    P[(u+v,0)]+=i*j
                    P[(u+v,1)]+=i*j
                else:
                    d,s=up[0 if p==0 else 1]
                    if s:
                        P[(u+v+(1<<k),(1+s)//2)]+=i*j
                        P[(u+v-(1<<k),(1+s)//2)]+=i*j
                    else:
                        P[(u+v+d*(1<<k),0)]+=i*j
                        P[(u+v+d*(1<<k),1)]+=i*j
                local+=1
        den=sum(P.values())
        scale=2<<k
        q=F(sum(p for (x,i),p in P.items() if i),den)
        E=F(sum(x*p for (x,i),p in P.items()),den)
        V=(F(sum(x*x*p for (x,i),p in P.items()),den)-E**2)/scale**2
        if q in (0,1): D=F(0)
        else:
            c=F(sum(x*p for (x,i),p in P.items() if i),den)-E*q
            D=c/(q*(1-q))/scale
        S=(q,D,V)
        assert S==update(a,b,up)
        cert(S,seed,k)
        moments+=1
        return P,S
    for _ in range(192):
        seed=F(rng.randrange(9),8),F(0),F(0)
        tree(4,seed)
    return dict(local_state_products=local,full_moments=moments)


if __name__=='__main__':
    s=json.dumps(dict(shallow_states=exhaustive(),Bernstein=bernstein(),full=full()),indent=2,sort_keys=True)+'\n'
    Path('PAIRWISE-PARITY-ADAPTIVE-FOUR-MODES-OPTIMALITY-REPLAY.json').write_text(s)
    print(s,end='')
