#!/usr/bin/env python3
"""Literal integer Brent checks and exact price comparisons for two exits."""
from fractions import Fraction as Q
from itertools import product
import json
from intervals import add,sub,mul,inv,pow_bounds,log_bounds,I
from verify_base import M as base,verify

def box(raw):
    start,n=zip(*raw);assert all(x>0 and x%2==0 for x in n)
    width=tuple(x//2 for x in n);W=[]
    for U,V,Z in base:
        for a,b,c in product(*(range(k)for k in width)):
            lane=(a,b,c)
            T=[]
            for i,F in enumerate((U,V,Z)):
                j=(i+1)%3
                if i==2:F=[(y,x,z)for x,y,z in F]
                T.append(tuple(((start[i]+x*width[i]+lane[i],start[j]+y*width[j]+lane[j]),u)for x,y,u in F))
            W.append(tuple(T))
    return W

def exact_fixture():
    R=[]
    for i in range(4):R.append(((2*i,2),(0,4),(0,2)))
    for i,j in product(range(2),repeat=2):R.append(((4*i,4),(4+2*j,2),(0,2)))
    support=[p for D in R for p in product(*(range(s,s+n)for s,n in D))]
    assert len(support)==len(set(support))==8*8*2
    assert set(support)==set(product(range(8),range(8),range(2)))
    A=[v for D in R for v in box(D)];assert len(A)==112
    assert verify((8,8,2),A)==16384
    counts=[]
    for i in (0,1):
        n=tuple(8 if j==i else 2 for j in range(3));B=[]
        for k in range(4): B+=box(tuple((2*k if j==i else 0,2)for j in range(3)))
        assert len(B)==28
        counts.append(verify(n,B))
    assert counts==[1024,1024]
    return dict(A_scalar_terms=len(A),A_literal_ordered_brent=16384,B_literal_ordered_brent=counts,
                tile_cells=len(support),A_children_per_width=28,B_children=28)

def root(f):
    l,h=Q('2.91'),Q('2.94')
    for _ in range(100):
        e=(l+h)/2;z=f(I(e))
        if z[0]>0:l=e
        elif z[1]<0:h=e
        else:break
    assert f(I(l))[0]>0>f(I(h))[1]
    return l,h

def spectra():
    w=mul(log_bounds(7),inv(log_bounds(2)))
    a=mul(I(Q(1,5)),add(w,I(2)))
    full=add(I(1),mul(I(2),a))
    def P(z):return sub(mul(I(28),add(pow_bounds(2,sub(I(3),mul(I(3),z))),pow_bounds(2,mul(I(-2),z)))),I(1))
    single=root(P)
    gap=sub(single,full);assert gap[0]>Q(1,5000)
    margin=sub(add(w,I(2)),sub(mul(I(3),single),I(4)));assert margin[0]>0
    return dict(single=list(map(str,single)),both=list(map(str,full)),gain=list(map(str,gap)),
         one_exit_support_slack=str(margin[0]),decimal_display=dict(single=[float(t)for t in single],
         both=[float(t)for t in full],gain=[float(t)for t in gap]))

def paid_dyadic(k,use):
    from functools import lru_cache
    @lru_cache(None)
    def f(i,j):
        s=i+j;x=k-3*i-2*j;y=k-2*i-3*j;z=k-s
        assert min(x,y,z)>=0
        W=2**(x+y+z)
        for axis in use:
            q=[x,y,z];q[axis]//=3;t=min(q)
            W=min(W,28**t*2**(x+y+z-5*t))
        if min(x,y)>=3 and z: W=min(W,28*(f(i+1,j)+f(i,j+1)))
        return W
    Z=f(0,0)
    return Z,f.cache_info().currsize

def finite_counts():
    S=[]
    for k in (24,48,96,192):
        a,ka=paid_dyadic(k,(0,));b,kb=paid_dyadic(k,(0,1));assert b<=a and ka==kb
        S.append(dict(side=f'2^{k}',fixed_B=str(a),adaptive_exit=str(b),states=ka,strict=b<a))
    assert any(z['strict']for z in S)
    return S

if __name__=='__main__':
    print(json.dumps(dict(brent=exact_fixture(),rates=spectra(),finite_dyadic_no_padding=finite_counts()),sort_keys=True),flush=True)
