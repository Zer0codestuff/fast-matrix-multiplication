"""Exact coefficient-geometry pilot for sharp monotone A staircases (raw tagged family only)."""
from itertools import product
from functools import lru_cache
from pathlib import Path
from random import Random
import sys,json,time
from scout_band_hole_rankone import Echelon


def schedule(widths,d,limit=None):
    """Best word packing on rho-coordinate prefixes; weighted deadline schedule."""
    L=d-1 if limit is None else limit
    ws=tuple(sorted((min(d,max(0,int(w)))for w in widths),reverse=True)[:L]);used=set();large=0;slots=[]
    for w in ws:
        t=next((k for k in range(w,0,-1)if k not in used),None)
        slots.append(t)
        if t is not None:used.add(t);large+=w
    return sum(ws)+large+sum(w==d for w in ws),ws,tuple(slots)

def B_schedule(widths,d,special=True):
    """Regular stars plus the separate B boundary19 e_X packet."""
    W=tuple(min(d,w) for w in widths);assert all(a>=b>=0 for a,b in zip(W,W[1:]))
    z=None
    for p in ([None]+list(range(len(W))) if special else [None]):
        I=tuple(j for j,w in enumerate(W)if w and j!=p)[:d-2]
        score,ws,slots=schedule([W[j]for j in I],d,len(I))
        v=score+(W[p]if p is not None else 0)
        X=(v,I,slots,p)
        if z is None or v>z[0]:z=X
    return z

def exact_dp(ws,d):
    """Independent exact optimum for small row-mask deadlines."""
    @lru_cache(None)
    def go(j,H):
        if j==len(ws):return 0
        w=ws[j];B=go(j+1,H)
        for k in range(w):
            if not (H>>k)&1:B=max(B,w+go(j+1,H|(1<<k)))
        return B
    return sum(ws)+sum(w==d for w in ws)+go(0,0)

def flag_count(V,h,d):
    def v(I):return tuple((i,1)for i in I)
    N=sum(not V.reduce(v([i])) for i in range(d)if i!=h)
    N+=sum(not V.reduce(v(sorted([i,h])))for i in range(d)if i!=h)
    N+=2*int(not V.reduce(v([h])))+int(not V.reduce(v(list(range(d)))))
    return N

def fixture(d,rr,K):
    # d coordinates in the rho basis, exact arbitrary rational increasing flag.
    E=Echelon();F=[E];B=tuple(range(d));P=(3 if d>=5 else d-1)
    V=[tuple((i,1)for i in B)] if K%3==0 else []
    if K%7==0:
        a,b=rr.sample(list(B),2);S=[i for i in B if i not in (a,b)];rr.shuffle(S)
        V=[((i,1),)for i in S]+[tuple(sorted(((a,1),(b,1)))),((a,1),)]
    else:
        V+= [tuple((i,z)for i in B if (z:=rr.choice((-1,0,0,0,1))))for _ in range(2*d)]
    V+=[((i,1),)for i in B]
    for r in V:
        W=Echelon();W.R={i:a.copy()for i,a in F[-1].R.items()}
        if W.add(r):F.append(W)
        if len(F)==d+1:break
    H=[h for h in B if h!=P];rr.shuffle(H);n=rr.randint(1,d-1);H=H[:n]
    W=tuple(rr.randint(0,d)for _ in H)
    live=sum(flag_count(F[w],h,d)for h,w in zip(H,W,strict=True));g,ws,J=schedule(W,d)
    assert g==exact_dp(ws,d) and live<=g,(d,K,W,live,g)
    return int(live==g)

def main(N=300):
    t0=time.monotonic();rr=Random(62051836);R=[]
    for d in range(3,10):
        equal=sum(fixture(d,rr,k)for k in range(N));R.append(dict(d=d,flags=N,equals=equal));print(R[-1],flush=True)
    out=dict(fixtures=R,secs=time.monotonic()-t0,scope='rational nested flags, explicitly includes exceptional codimension-one pair-sum hyperplanes; greedy checked against independent subset DP')
    Path('B-E35-STAIRCASE-A-COHORT-OPTIMALITY-SANITY.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main(int(sys.argv[1])if len(sys.argv)>1 else 300)
