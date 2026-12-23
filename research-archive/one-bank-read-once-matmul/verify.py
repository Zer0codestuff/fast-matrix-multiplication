#!/usr/bin/env python3
"""Finite diagnostics for the one-bank frontier, not a proof of exponents."""
from collections import Counter
from fractions import Fraction as F
import json
from random import Random

rng = Random(1254)

def omega(a, b, c):
    x, y, z = sorted(map(F, (a, b, c)), reverse=True)
    if not z or z * (x+y) <= x*y:
        return x+y
    return (x*y+x*z+y*z)**2/(4*x*y*z)


def arithmetic_ledger():
    # p=1, b=2, s=2; the manuscript's macrolabel and fitting example.
    a, d = F(1,12), F(121,624)
    c = d-a
    u, v = 1-a, 1+a
    assert u+v == 2 and F(2)-c > v
    cost = omega(a,c,a)+max(F(3), 2-c-v+omega(u,v,u))
    assert cost == 3+F(9025,43056)
    assert 2+(omega(1,1,1)-1)-cost == F(1739,43056)
    inside, outside = (F(2,3),F(4,3),F(2,3)),(F(1,3),F(2,3),F(1,3))
    assert tuple(x+y for x,y in zip(inside,outside)) == (1,2,1)
    assert max(sum(inside)-v for v in inside) == 2
    assert omega(*inside) == F(25,12) and omega(*outside) == F(25,24)
    assert sum(map(lambda w: omega(*w), (inside,outside))) == F(25,8)
    assert 2+omega(*outside) == F(73,24)
    assert omega(1,1,1)+omega(0,1,0) == F(13,4)
    near=(F(1),F(7,6),F(1))
    g=max(sum(near)-x for x in near)
    w=omega(*near)
    assert w==F(50,21) and g*g<2*w
    assert 2+(1-2/g)*w==2+F(50,273) < 2*g-2==F(7,3)
    nchecked = 0
    for k in range(1,257):
        u=F(k,256)
        assert omega(u,1-u,u)>1  # strict outside zero even in flattening regime
        if u <= F(1,2):
            assert omega(u,1-u,u) == 1+u*u/(4*(1-u))
        nchecked += 1
    for a in range(1,5):
        for b in range(1,5):
            for c in range(1,min(a,b)+1):
                for k in range(15*c,20*c+1):
                    # [c,4c/3] exactly, denominator 15.
                    s, r = F(k,15), F(k,15)-c
                    t = s/2
                    low = a+b-s+omega(r,c,c)
                    up = a+b+2*c-2*s+omega(r,t,t)
                    assert low == up == a+b+2*c-s
                    nchecked += 1
                for k in range(8*c,4*(a+b)+1):
                    s = F(k,4)
                    lo, hi = max(0,s-b),min(s,a)
                    x = min(max(s/2,lo),hi)
                    assert c <= x and c <= s-x
                    assert max(s,x+c,s-x+c) == s
                    for j in range(21):
                        t = lo+(hi-lo)*F(j,20)
                        assert omega(x,s-x,c) <= omega(t,s-t,c)
                        nchecked += 1
    return nchecked


def add(a,b,p):
    return tuple((x+y)%p for x,y in zip(a,b))


def scale(a,s,p):
    return tuple(x*s%p for x in a)


def mul(a,b,p):
    # Separate coefficient expansion: squarefree binary supports 0..3.
    out = [0]*4
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i&j == 0:
                out[i|j] += x*y
    return tuple(x%p for x in out)


def inverse(a,p):
    g = pow(a[0],-1,p)
    e = scale((0,*a[1:]), -g,p)
    return scale(add(add((1,0,0,0),e,p),mul(e,e,p),p),g,p)


def mixed_identity():
    nchecked = 0
    for p in (2,3,7,101):
        for _ in range(750):
            f,g = tuple(rng.randrange(p) for _ in range(4)),(rng.randrange(1,p),*(rng.randrange(p) for _ in range(3)))
            gi = inverse(g,p)
            assert mul(gi,g,p) == (1,0,0,0)
            h = mul(f,gi,p)
            v = (f[3]-h[0]*g[3]-h[1]*g[2]-h[2]*g[1])*gi[0] % p
            assert h[3] == v
            assert mul(h,g,p) == f
            # No X-first on either side: arbitrary Y-first allowed and
            # the mixed coefficient is just linear transport.
            f,g = (f[0],0,*f[2:]),(g[0],0,*g[2:])
            h = mul(f,inverse(g,p),p)
            assert h[1] == 0
            assert h[3] == (f[3]-h[0]*g[3])*gi[0]%p
            nchecked+=1
        # Terminal zero after first read is not enough if X is read again.
        forgotten = (0,0,0,0)
        assert forgotten[1] == 0
        x_reread,y_raw = (0,1,0,0),(0,0,1,0)
        assert mul(x_reread,y_raw,p) == (0,0,0,1)
    return nchecked


def taped_strip(A,B,r,t,c):
    I,K,J = len(A),len(B),len(B[0])
    seen_a,seen_b,emits = Counter(), Counter(), Counter()
    result = {}
    for i in range(0,I,r):
        rows = list(range(i,min(i+r,I)))
        acc = {(ii,jj):0 for ii in rows for jj in range(J)}
        for k in range(0,K,t):
            inds = list(range(k,min(k+t,K)))
            slab = {(ii,kk):A[ii][kk] for ii in rows for kk in inds}
            seen_a.update(slab.keys())
            for j in range(0,J,c):
                cols = list(range(j,min(j+c,J)))
                buffer = {(kk,jj):B[kk][jj] for kk in inds for jj in cols}
                seen_b.update(buffer.keys())
                assert len(acc)+len(slab)+len(buffer) <= r*J+r*t+t*c
                for ii in rows:
                    for jj in cols:
                        acc[ii,jj] += sum(slab[ii,kk]*buffer[kk,jj] for kk in inds)
        for index,val in acc.items():
            emits[index] += 1
            result[index] = val
    ideal = {(i,j):sum(A[i][k]*B[k][j] for k in range(K)) for i in range(I) for j in range(J)}
    assert ideal == result
    assert len(seen_a) == I*K and set(seen_a.values()) == {1}
    assert len(seen_b) == K*J and set(seen_b.values()) == {(I+r-1)//r}
    assert len(emits) == I*J and set(emits.values()) == {1}
    return len(emits)


def strip_ledger():
    nchecked = 0
    for _ in range(180):
        I,K,J = (rng.randrange(1,13) for _ in range(3))
        r,t,c = rng.randrange(1,I+1),rng.randrange(1,K+1),rng.randrange(1,J+1)
        A = [[rng.randrange(-9,10) for _ in range(K)] for _ in range(I)]
        B = [[rng.randrange(-9,10) for _ in range(J)] for _ in range(K)]
        nchecked += taped_strip(A,B,r,t,c)
        nchecked += taped_strip(A,B,I,t,J)
    return nchecked

def extended_frontier():
    nchecked=0
    cubic=lambda x:4*x*x*x-4*x*x-15*x+16
    assert cubic(F(1859911,10**6))<0<cubic(F(1859912,10**6))
    for i in range(129,192):  # c=1, s from just above 4/3 up to 2
        s=F(i,96)
        r=s-1
        lo,hi=s/2,F(1)
        fits=lambda q:4*q*q<=s*omega(r,q,q)
        assert fits(lo)
        if fits(hi):
            lo=hi
            assert s>F(3,2) and cubic(s)>=0
            assert 2-s-2*lo+omega(r,lo,lo)==-s+omega(r,1,1)
        else:
            if s>F(3,2):
                assert cubic(s)<0
            for _ in range(36):
                mid=(lo+hi)/2
                if fits(mid):
                    lo=mid
                else:
                    hi=mid
            assert lo>s/2 and fits(lo) and not fits(hi)
        assert r+lo<=s and F(2)*lo>=s
        assert omega(r,lo,lo)-2*lo<omega(r,s/2,s/2)-s
        nchecked+=1
    return nchecked


def timing_ledger():
    nchecked=0
    for w in range(37):
        for l in range(1,13):
            for i in range(w+1):
                for j in range(i,min(i+l,w)+1):
                    assert sum((i-z)//(2*l)==(j-z)//(2*l) for z in range(2*l))>=l
                    nchecked+=1
            for z in range(2*l):
                starts=(0-z)//(2*l)
                ends=(w-z)//(2*l)
                assert ends-starts+1<=2+F(w+1,2*l)
                nchecked+=1
    for p in (1,2,3,7):
        for b in range(p+1,p+10):
            for j in range(1,40):
                v=2*p+F(j,40)*(b-p)
                w=omega(p,b,p)
                rate=omega(p,v-p,p)
                assert w-rate==(b+p-v)*(1-F(p*p,4*b*(v-p)))
                assert w-rate<=(b+p-v)*(1-F(p*p,4*b*b))
                nchecked+=2
    # Zeros and nonzero canceling pairs can all be omitted. Their logical
    # reads remain in the trace and their shared primal values are unchanged.
    for p in (2,3,7,101):
        for _ in range(120):
            target=(rng.randrange(p), rng.randrange(p))
            pad=(rng.randrange(1,p),rng.randrange(p))
            opposite=tuple(-x%p for x in pad)
            maps=((0,0),target,pad,opposite)
            for x in range(p if p<10 else 11):
                yy=(rng.randrange(p),rng.randrange(p))
                mix=lambda inds:x*sum(maps[j][0]*yy[0]+maps[j][1]*yy[1] for j in inds)%p
                assert mix(range(4))==mix((1,))
                nchecked+=1
    return nchecked


if __name__ == '__main__':
    print(json.dumps({'arithmetic_ledger_checks':arithmetic_ledger(),
                      'quotient_identity_checks':mixed_identity(),
                      'checked_strip_outputs':strip_ledger(),
                      'expanded_frontier_checks':extended_frontier(),
                      'timing_and_retention_checks':timing_ledger(),
                      'status':'finite-diagnostics-pass'},sort_keys=True))
