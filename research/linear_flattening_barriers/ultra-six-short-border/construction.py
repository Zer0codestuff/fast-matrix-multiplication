#!/usr/bin/env python3
"""Short integer three-slice rank-separation candidates."""
import math
import random


def matrices(d, extra=0, seed=0):
    assert d % 4 == 0 and d >= 4
    s, n = d//2, 3*d//2
    js = [i for i in range(d) if i % 4 < 2]
    c = [[int(i == j) for j in range(n)] for i in range(d)]
    h = [[0]*n for _ in range(d)]
    g = random.Random(seed)
    for i in range(d-2):
        for j in range(d):
            h[i][j] = g.randrange(-extra, extra+1)
    h[d-2][d-1] = -1
    for j,i in enumerate(js):
        h[i][d+j] = 1
    f = [[-(c[i-1][j] if i >= 1 else 0)-(h[i-2][j] if i >= 2 else 0)
          for j in range(n)] for i in range(d)]
    prod = [[sum(h[i][k]*f[k][j] - f[i][k]*h[k][j] for k in range(d))
             for j in range(n)] for i in range(d)]
    a = f + [[-x for x in prod[i]] for i in js]
    b = h + [[-x for x in prod[i+2]] for i in js]
    return a, b


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def comm(a,b):
    return [[x-y for x,y in zip(u,v)] for u,v in zip(mul(a,b),mul(b,a))]


def rank(a, p):
    a=[[x%p for x in row] for row in a]
    q=0
    for i in range(len(a[0])):
        at=next((k for k in range(q,len(a)) if a[k][i]),None)
        if at is None:
            continue
        a[at],a[q]=a[q],a[at]
        inv = pow(a[q][i],-1,p)
        for k in range(q+1,len(a)):
            t=a[k][i]*inv % p
            if t:
                a[k]=[(x-t*y)%p for x,y in zip(a[k],a[q])]
        q+=1
        if q==len(a):
            break
    return q


if __name__ == '__main__':
    for d in (4,8,12,16,20,24,28,32,40,44):
        for extra in (0,1):
            a,b=matrices(d,extra)
            g=comm(a,b)
            assert all(not x for row in g[:d] for x in row)
            print(d,extra,len(a),rank(g,1009),max(abs(x) for m in (a,b) for row in m for x in row))
