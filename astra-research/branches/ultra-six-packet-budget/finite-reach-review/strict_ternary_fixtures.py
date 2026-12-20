#!/usr/bin/env python3
"""Strict ternary reserve and rank-3 matrix padding certificates."""
from itertools import product,combinations
from math import gcd
import json

def solve(a,b,sgn=1):return tuple(x+sgn*y for x,y in zip(a,b))
def mul(q,a):return tuple(q*x for x in a)
def e(i,n):return tuple(int(i==j) for j in range(n))
def ray(a):return tuple(next(x//abs(x) for x in a if x)*j//gcd(*a) for j in a)
def ev(T,dims):return [sum(a[i]*b[j]*c[k] for a,b,c in T)for i,j,k in product(*(range(d)for d in dims))]
PATHS=(((0,2,-1),(1,0,-1)),((0,1,1),(2,0,1)))
FRAMES=((((1,0,-1),(-1,1,1),(0,0,1)),((1,1,0),(0,1,0),(1,0,1))),(((1,1,0),(0,1,0),(1,1,1)),((1,0,-1),(-1,1,0),(0,0,1))))

def reserve():
    p,q=e(0,2),e(1,2);z=e(0,3);T=[(solve(p,q),z,z)]
    for i,(V,W)in enumerate(FRAMES):T.extend((mul((-1)**i,p),b,c)for b,c in zip(V,W))
    assert all(sum(ray(a)==ray(b)for a,b in zip(u,v))<2 for u,v in combinations(T,2))
    assert ev(T,(2,3,3))==ev(T[:1],(2,3,3));counts=[len(T)];checks=0
    def move(K,R):
        nonlocal checks
        assert len(R)<=len(K)<=2 and all(abs(x)<=1 for row in R for v in row for x in v)
        assert ev([T[j]for j in K],(2,3,3))==ev(R,(2,3,3));checks+=18
        for i,k in enumerate(K):T[k]=R[i]if i<len(R)else None
        counts.append(sum(t is not None for t in T))
    for t,P in zip((1,4),PATHS):
        for i,j,s in reversed(P):
            a,b,c=T[t+i];af,B,C=T[t+j];assert a==af
            move((t+i,t+j),[(a,solve(b,B,-s),c),(a,B,solve(C,c,s))])
    for i in (1,2):move((1+i,4+i),[])
    move((0,4),[(q,z,z)])
    assert [v for v in T if v]==[(q,z,z),(p,z,z)] and counts==sorted(counts,reverse=True)
    return dict(initial=7,final=2,path_counts=counts,initial_pairs_checked=21,local_coefficients=checks,max_abs_factor=1)


def padding():
    d=4;g=5;p=d+2;I=3;J=3;Z=e(0,p);target=[]
    U=[e(i,3)for i in range(3)]+[(1,1,1)];latent=e(0,3);UC=U+[latent]
    gram=lambda i,j:sum(a*b for a,b in zip(U[i],U[j]))
    for i,j in product(range(d),repeat=2):
        c=1 if (i,j)==(I,J) else gram(i,j)
        if c:target.append((e(i,d),e(j,g),mul(c,Z)))
    target.append((e(I,d),e(J,g),e(1,p)))
    for i in range(d):target.append((e(i,d),e(g-1,g),e(2+i,p)))
    # W_33=3; center=1; two ternary corrections -1,-1; extra latent dot=+1.
    a,b=q1,q2=-1,-1
    S=[]
    for i in range(3):S.append((tuple(u[i]for u in U),tuple(v[i]for v in UC),Z))
    S.append((e(I,d),e(J,g),solve(solve(e(1,p),e(2+I,p),-1),Z,q1)))
    S.append((e(I,d),solve(e(J,g),e(g-1,g)),solve(e(2+I,p),Z,q2)))
    for i in range(d):
        if i!=I:S.append((e(i,d),e(g-1,g),solve(e(2+i,p),Z,-U[i][0])))
    assert len(S)==8 and all(abs(x)<=1 for t in S for v in t for x in v)
    actual=ev(S,(d,g,p));expect=ev(target,(d,g,p));assert actual==expect
    return dict(payload_shape=[d,g,p],ternary_products=len(S),exact_payload_coefficients=len(expect),large_unpadded_correction=1-gram(I,J),padded_internal_split=[q1,q2],zero_coefficients=expect.count(0))

if __name__=='__main__':print(json.dumps(dict(reserve=reserve(),padding=padding()),sort_keys=True))
