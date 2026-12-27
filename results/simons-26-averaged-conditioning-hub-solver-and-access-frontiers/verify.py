#!/usr/bin/env python3
"""Deterministic finite checks for PROOF.md. No external packages."""
import sys
if not __debug__:
    sys.exit(2)

from fractions import Fraction as F
from math import sqrt, ceil, cos, sin, pi
from random import Random
from itertools import product, permutations
from collections import Counter

rng = Random(260205394)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def norm(a):
    return sqrt(dot(a, a))


def add(a, b, t=1):
    return [x+t*y for x, y in zip(a, b, strict=True)]


def scale(a, t):
    return [x*t for x in a]


def T(a):
    return list(map(list, zip(*a, strict=True)))


def mv(a, x):
    return [dot(row, x) for row in a]


def mm(a, b):
    return T([mv(a, x) for x in T(b)])


def eye(n, d=1):
    return [[d*int(i == j) for j in range(n)] for i in range(n)]


def shift(a, d):
    return [add(r, s) for r, s in zip(a, eye(len(a), d))]


def block(a, t):
    n = len(a)
    return [r+s for r, s in zip(eye(n, t), a)] + [
        r+s for r, s in zip(T(a), eye(n, -t))]


def solve(a, b):
    u = [r[:] + [x] for r, x in zip(a, b, strict=True)]
    for i in range(len(u)):
        j = max(range(i, len(u)), key=lambda j: abs(u[j][i]))
        u[i], u[j] = u[j], u[i]
        assert u[i][i] != 0
        u[i] = [x/u[i][i] for x in u[i]]
        for j in range(len(u)):
            if i != j:
                u[j] = add(u[j], u[i], -u[j][i])
    return [r[-1] for r in u]


def eig(a):
    """Small real symmetric Jacobi diagonalization."""
    a = [r[:] for r in a]
    n = len(a)
    if n == 1:
        return [a[0][0]]
    for _ in range(80):
        for i in range(n):
            for j in range(i):
                d = a[i][j]
                if abs(d) <= 1e-14:
                    continue
                z = (a[j][j]-a[i][i])/(2*d)
                t = (1 if z >= 0 else -1)/(abs(z)+sqrt(1+z*z))
                c = 1/sqrt(1+t*t)
                s = t*c
                for l in range(n):
                    if l != i and l != j:
                        x, y = a[i][l], a[j][l]
                        a[l][i] = a[i][l] = c*x-s*y
                        a[l][j] = a[j][l] = s*x+c*y
                a[i][i] -= t*d
                a[j][j] += t*d
                a[i][j] = a[j][i] = 0.
        if max(abs(a[i][j]) for i in range(n) for j in range(i)) <= 1e-12:
            return sorted(a[i][i] for i in range(n))
    raise ArithmeticError("Jacobi iteration")


def exponents():
    for r in (1, 2):
        for p in (F(1,8), F(1,4), F(1,2), F(2,3), F(1), F(2), F(19)):
            q = 1/(1+r*p)
            assert q == (1-q)/(r*p)
            assert (2-1/(r*p) < 0) == (p < F(1,2*r))
            for a in (F(1,10), F(1,3), F(2,3), F(1), F(2)):
                h = min(a, 1/p)
                assert 2+(a-h)/r < 2+a/r
                assert (2+2*a*p < 2+a/r) == (p < F(1,2*r))
                assert (2+a*p < 2+a/r) == (p < F(1,r))
                for w in (F(2), F('2.371339'), F('2.37115924'), F(3)):
                    beta = min(w, 2+a/r)
                    assert (2+2*a*p < beta) == (p < (beta-2)/(2*a))
                    args = {F(0), F(1), a*p}
                    pad = min(max(2,1+x)+max(0,a-x/p) for x in args)
                    assert (pad < beta) == ((2+a==beta or p < max((beta-1)/a,1/(2+a-beta))) and beta>2)
                    assert w*(2/w) == 2
                    u = max(F(0),1/(r*p)-2)
                    sat = r*(w-2)
                    for theta in (F(0),sat/3,sat,2*sat):
                        e = (2+u+theta/r)/(w+u)
                        assert w*e == 2+theta/r+u*(1-e)
                        if 2*r*p <= 1:
                            core = (1+p*theta)/(1+p*sat)
                            assert e == core
                            assert core*(1+p*sat)-1 == p*theta
                            assert min(w,w*e) == w*min(1,core)
                        else:
                            assert w*e == 2+theta/r
                    if p < F(1,2*r):
                        assert (w-2)*u/(w+u) == (w-2)/(1+w*p*r/(1-2*p*r))
    for i in range(1, 15):
        n = 2**i
        for k in {1, n//2, int(sqrt(n)), n-1}:
            if k*k <= n:
                assert k**3 <= n*k
            else:
                assert n*n <= n*k*k
    print("exponents, padding optimization, hub transition OK")


def acd(rows, target, mu, dual, steps):
    """Two-sequence iteration and simultaneous lazy representation."""
    a = rows if dual else T(rows)
    L = [dot(v, v) for v in a]
    w = [sqrt(t) for t in L]
    prob = [t/sum(w) for t in w]
    th = min(.5, sqrt(mu)/sum(w))
    # In dual mode store L^T x and L^T z. Otherwise store x,z and Ax,Az.
    size = len(a[0]) + (0 if dual else len(a))
    x, z = [0.]*size, [0.]*size
    lazy = [[0., 0.] for _ in x]
    R = eye(2)
    M = [[1/(1+th), th/(1+th)], [th/(1+th), 1/(1+th)]]
    for step in range(steps):
        i = rng.choices(range(len(a)), weights=prob)[0]
        y = scale(add(x, z, th), 1/(1+th))
        g = dot(y, a[i])-target[i] if dual else dot(add(y[len(a):], target, -1), a[i])
        v = a[i] if dual else eye(len(a))[i]+a[i]
        dx, dz = -g/L[i], -th*g/(prob[i]*mu)
        x = add(y, v, dx)
        z = add(add(scale(z, 1-th), y, th), v, dz)
        R = mm(M, R)
        delta = solve(R, [dx, dz])
        for j, u in enumerate(v):
            if u:
                lazy[j] = add(lazy[j], delta, u)
        if step % 8 == 7 or step == steps-1:
            for j, vec in enumerate(lazy):
                assert norm(add(mv(R, vec), [x[j], z[j]], -1)) < 2e-10
            # Rebase for this float check only.
            lazy = T([x,z])
            R = eye(2)
    return x if dual else x[:len(a)]


def sketch(q):
    n = len(q)
    k = len(q[0])
    h = 1 << (n-1).bit_length()
    u = [scale(row, rng.choice((-1,1))) for row in q]+[[0]*k for _ in range(h-n)]
    d = 1
    while d < h:
        for i in range(0,h,2*d):
            for j in range(i,i+d):
                x,y = u[j],u[j+d]
                u[j],u[j+d] = add(x,y),add(x,y,-1)
        d *= 2
    assert max(norm(add(x,scale(y,h),-1)) for x,y in
               zip(mm(T(u),u), mm(T(q),q))) < 1e-9
    s = 512*k
    v = [u[rng.randrange(h)] for _ in range(s)]
    return [scale(r,1/s) for r in mm(T(v),v)]


def hubs():
    for n,k in [(13,1),(16,3),(16,4),(12,5)]:
        for heavy,light in [(4,1),(1,4),(2,2)]:
            a = eye(n)
            for i,row in enumerate(a):
                for j in range(n):
                    if i>=n-k or j==0 or j==(i+1)%(n-k):
                        row[j] += rng.uniform(-.08,.08)
                a[i] = scale(row, heavy if i>=n-k else light)
            assert sum(all(x!=0 for x in row) for row in a)==k
            assert all(row[0]!=0 for row in a)
            ev = eig(mm(a,T(a)))
            assert ev[0]>.25
            assert abs(sum(ev)-sum(dot(v,v) for v in a)) < 1e-9
            x = [rng.uniform(-1,1) for _ in range(n)]
            b = mv(a,x)
            if k*k > n:
                sol = acd(a,b,.25,False,5500)
            else:
                l,f = a[:-k],a[-k:]
                y = acd(l,b[:-k],.25,True,3600)
                q = T([add(r,acd(l,mv(l,r),.25,True,3600),-1) for r in f])
                assert max(norm(r) for r in mm(l,q)) < 1e-8
                gram = mm(T(q),q)
                assert max(norm(add(v,w,-1)) for v,w in zip(mm(f,q),gram)) < 1e-8
                h = sketch(q)
                assert min(eig([add(v,w,-.5) for v,w in zip(h,gram)]))>0
                assert min(eig([add(scale(v,1.5),w,-1) for v,w in zip(gram,h)]))>0
                sol = y
                for _ in range(90):
                    sol = add(sol,mv(q,solve(h,add(b[-k:],mv(f,sol),-1))),.5)
            assert norm(add(sol,x,-1)) < 1e-7*norm(x)
            assert norm(add(mv(a,sol),b,-1)) < 1e-7*norm(b)
    print("12 hub solves, heavy/light/mixed scales, lazy coordinates, Walsh, projection OK")


def shifted():
    for r in (1,2):
        n = 7
        a = [[F(rng.randint(-5,5),30) for _ in range(n)] for _ in range(n)]
        a = shift(a,F(1))
        if r==2:
            a = mm(T(a),a)
        c = mm(T(a),a) if r==1 else a
        t = F(1,2)
        p = shift(c,t**(3-r))
        v = [F(i-3,3) for i in range(n)]
        if r==1:
            w = solve(block(a,t),[F(0)]*n+v)
            assert w[n:] == scale(solve(p,v),-t)
        core = block(a,t) if r==1 else p
        d = len(core)
        tail = [F(1,3)]*6
        h = [row+[F(0)]*6 for row in core] + [[F(0)]*d+row for row in eye(6,t)]
        R = eye(d+6,F(1))
        for i,u in enumerate(tail):
            if i == 0:
                R[d+i][:d] = [F(1,d)]*d
            else:
                R[d+i][0] = u
        target = v*(d//n)+[F(0)]*6
        g = mm(T(R),mm(h,R))
        assert mv(R,solve(g,mv(T(R),target))) == solve(h,target)
        assert all(g[i][0] for i in range(d,d+6))
        assert all(g[d][j] for j in range(d))
        assert sum(x!=0 for row in g for x in row) <= d*d+2*d+16
        # The same rational preconditioner recurrence, with inexact inner solves.
        c = [list(map(float,row)) for row in c]
        p = [list(map(float,row)) for row in p]
        lo = min(eig(c))
        assert lo>0
        low = min(.5,lo/(lo+float(t**(3-r))))
        alpha,beta = (1+low)/(1-low),2/(1-low)
        x = list(map(float,v))
        b = mv(c,x)
        def approx(y):
            z = solve(p,y)
            return add(z,[rng.uniform(-1,1) for _ in z],norm(z)*1e-13)
        prev, cur = [0.]*n,scale(approx(b),beta/alpha)
        u,w = 1.,alpha
        for _ in range(ceil(20/sqrt(low))):
            s = 2*alpha*w-u
            nxt = add(scale(add(scale(cur,alpha),approx(add(b,mv(c,cur),-1)),beta),2*w/s),prev,-u/s)
            prev,cur,u,w = cur,nxt,w,s
        assert norm(add(cur,x,-1)) < 1e-9
    print("rational saddle inverse, connected star congruence, inexact Chebyshev OK")


def parity():
    # Exhaustion of a finite analogue for adaptive forward/transpose basis probes.
    m = 5
    counts = [Counter(), Counter()]
    for perm in permutations(range(m)):
        for signs in product([-1,1],repeat=m):
            neg = sum(perm[i]>perm[j] for i in range(m) for j in range(i))
            det = (-1)**(neg+signs.count(-1))
            j,transcript = 0,[]
            for i in range(m-1):
                u = perm.index(j) if i%2 else j
                ans = (u if i%2 else perm[u],signs[u])
                transcript.append(ans)
                j = (ans[0]+ans[1]+i)%m
            counts[int(det==1)][tuple(transcript)] += 1
    assert counts[0] == counts[1]
    # Dense rotations of the two parity types. Stronger precision than needed
    # here is avoided by using a moderate damping on these particular examples.
    for m in (4,8,12):
        h = eye(m)
        for i in range(m):
            for j in range(i):
                t = rng.uniform(-pi,pi)
                u,v = h[i],h[j]
                h[i],h[j] = add(scale(u,cos(t)),v,sin(t)),add(scale(v,cos(t)),u,-sin(t))
        for bad in (False,True):
            q = eye(m,-1)
            for i in range(2,m,2):
                t = (i-1)*pi/m
                q[i][i:i+2],q[i+1][i:i+2] = [cos(t),-sin(t)],[sin(t),cos(t)]
            if bad:
                q[0][0]=1
            q = mm(h,mm(q,T(h)))
            b = [add(u,v,-1) for u,v in zip(eye(m),q)]
            assert all(all(abs(y)>1e-12 for y in row) for row in b)
            if not bad:
                inv = T([solve(b,v) for v in eye(m)])
                assert max(norm(add(add(u,v),w,-1)) for u,v,w in zip(inv,T(inv),eye(m))) < 1e-10
                z = [v[2:] for v in b[2:]]
                s = mm([v[2:] for v in b[:2]],T([solve(z,v) for v in T([v[:2] for v in b[2:]])]))
                reduced = [add(row[:2],v,-1) for row,v in zip(b,s)]
                assert norm(add(solve(reduced,[1,0]),[v[0] for v in inv[:2]],-1))<1e-10
            b[0] = scale(b[0],1/(100*ceil(sqrt(m))))
            t = 5e-4/m
            for r,mat in [(1,block(b,t)),(2,shift(mm(b,T(b)),t*t))]:
                e = eye(len(mat))[0]
                x = solve(mat,e)
                score = norm(x)*t**r
                assert score>.5 if bad else score<.1
                assert norm(add(mv(mat,x),e,-1))<2e-6
                if bad:
                    y = T(h)[0]
                    y[0] *= 100*ceil(sqrt(m))
                    assert norm(mv(T(b),y)) < 1e-10
                    assert abs(y[0])/norm(y)>.5
    print("3840 signed permutations, adaptive parity, dense Cayley and damped gap OK")


def polynomials():
    for r in (1,2):
        for k in (1,3,7):
            a = [1.,1.5,2.,3.,4.]+[8.+10*i for i in range(k)]
            L = 4**(2/r)
            for v in a:
                y = v**(2/r)
                z = (L+1-2*y)/(L-1)
                w = (L+1)/(L-1)
                f,g,s,t = 1.,z,1.,w
                for _ in range(39):
                    f,g,s,t = g,2*z*g-f,t,2*w*t-s
                err = g/t
                for u in a[5:]:
                    err *= 1-y/u**(2/r)
                assert abs(err)<1e-8
    for m in (4,8,16,32):
        n = m*m
        for p in (1,2,4):
            h = m**(1/p)
            # Spectrum of a padded projection-scaled dense core.
            moment = (m-1)*h**p + n-m+1
            assert moment <= 2*n
            core = [[h*(i==j)-(h-1)/m for j in range(m)] for i in range(m)]
            vals = eig(core)
            assert abs(sum(v**p for v in vals)+n-m-moment) < 1e-8
            assert m*sum(map(norm,core)) >= n*h/sqrt(2)
            # Exact two-dimensional reduction of the star on the hub and
            # the normalized all-ones vector of its leaves.
            h = n**(1/p)
            off = sqrt(n-1)/(10*n)
            lo,hi = eig([[h,off],[off,1.]])
            assert lo >= .9 and hi <= h+.1
            assert ((n-2+hi**p+lo**p)/n)**(1/p)/lo < 3
            degrees = [n]+[2]*(n-1)
            lengths = [sqrt(h*h+off*off)]+[sqrt(1+1/(100*n*n))]*(n-1)
            optimum = dot(degrees,lengths)
            assert optimum >= n*h
            for weights in (lengths, [1]*n, [v/vv for v,vv in zip(lengths,degrees)]):
                cost = dot(degrees,weights)*max(x/y for x,y in zip(lengths,weights))
                assert cost >= optimum*(1-1e-11)
    print("outlier polynomials, block and star moments OK")


if __name__ == "__main__":
    exponents()
    hubs()
    shifted()
    parity()
    polynomials()
    print("PASS")
