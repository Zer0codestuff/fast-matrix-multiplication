"""Finite QA for the additive-compound quotient bound, no B code."""
from itertools import combinations
from random import Random

def rank(cols):
    piv={}
    for v in cols:
        while v:
            h=v.bit_length()-1
            if h in piv:v^=piv[h]
            else:piv[h]=v;break
    return len(piv)

def additive_compound(cols,w,identity):
    P=list(combinations(range(w),2));J={p:i for i,p in enumerate(P)}
    ret=[]
    for a,b in P:
        x=1<<J[a,b] if identity else 0
        for c in range(w):
            if c!=b and cols[a]>>c&1:x^=1<<J[tuple(sorted((b,c)))]
            if c!=a and cols[b]>>c&1:x^=1<<J[tuple(sorted((a,c)))]
        ret.append(x)
    return ret

def test_diag():
    rng=Random(1703)
    for w in range(3,10):
        minr=w*(w-1)//2-w*w//4
        def chk(i):return rank(additive_compound([(i>>(w*j))&((1<<w)-1) for j in range(w)],w,True))
        if w<=4:
            vals=[chk(i) for i in range(1<<(w*w))]
            assert min(vals)==minr
            print(f"w{w}: all {len(vals)} binary X; min {min(vals)}, achievers {vals.count(minr)}")
        else:
            assert all(chk(rng.randrange(1<<(w*w)))>=minr for _ in range(800))
            sharp=[0 if i<w//2 else 1<<i for i in range(w)]
            assert rank(additive_compound(sharp,w,True))==minr
            print(f"w{w}: 800 sampled binary X plus sharp balanced diagonal, minimum target {minr}")

test_diag()
