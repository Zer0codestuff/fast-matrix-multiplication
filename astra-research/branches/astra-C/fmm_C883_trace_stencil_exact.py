"""Exact binary trace-stencil checks with field bitsets, no external dependencies."""
from itertools import combinations
from functools import lru_cache

def setup(u,irr):
    mask=(1<<u)-1
    def mul(a,b):
        s=0
        while b:
            if b&1:s^=a
            b>>=1;a<<=1
            if a>>u:a^=irr
        return s&mask
    def pow_(a,k):
        p=1
        while k:
            if k&1:p=mul(p,a)
            a=mul(a,a);k>>=1
        return p
    return mul,pow_

def run(u,ell,irr,k):
    mul,pw=setup(u,irr)
    Q=1<<ell
    assert pw(2,(1<<u)-1)==1 and len({pw(2,j) for j in range((1<<u)-1)})==(1<<u)-1
    ts=[t for t in range(1<<u) if pw(t,Q)==t]
    assert len(ts)==Q
    tset=set(ts)
    label=next(t for t in range(1<<u) if t not in tset)
    def fac(t,g):
        value=0
        for j in range(k):
            value|=mul(t,pw(t^g,j))<<(u*j)
        return value
    V=[fac(t,g) for t in ts if t for g in (0,label)]
    assert len(set(V))==2*(Q-1) and 0 not in V
    if k>=3:
        src=set(V)
        assert all(a^b not in src for a,b in combinations(V,2))
    n=0
    for g in (0,label):
        facs=[fac(t,g) for t in ts]
        assert facs[0]==0
        cols=[(1<<len(ts))-1]+[sum(1<<t for t,F in enumerate(facs) if F>>i&1) for i in range(k*u)]
        # Triple bitwise products with constant included also cover ≤2 moments.
        for i,a in enumerate(cols):
            for j,b in enumerate(cols[i:],i):
                for c in cols[j:]:
                    assert (a&b&c).bit_count()%2==0
                    n+=1
    print("ell",ell,"extension degree",u,"k",k,"tags",2,"verified moments",n)

# u=8: x^8+x^4+x^3+x^2+1; u=14: x^14+x^5+x^3+x+1.
run(8,4,0x11d,2)
run(14,7,0x402b,3)
