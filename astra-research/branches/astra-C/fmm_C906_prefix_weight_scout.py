"""Finite QA for the odd-prime relative-label systematic prefix objective."""
from itertools import combinations_with_replacement
from random import Random
import numpy as np

def stats(d,t,exact=False):
    n=1<<d; W=np.array([2**x.bit_count() for x in range(n)],dtype=float)
    U=np.array([[(b&x).bit_count()%2 for x in range(n)] for b in range(n)],dtype=np.int16)
    def val(v):return float(np.dot(W,np.exp2(-v)))
    best=(np.inf,())
    if exact:
        for B in combinations_with_replacement(range(1,n),t):
            x=val(U[list(B)].sum(axis=0))
            if x<best[0]:best=(x,B)
    else:
        rng=Random(1700+20*d+t)
        for rep in range(12):
            B=[1<<(i%d) if rep%2 else rng.randrange(1,n) for i in range(t)]
            V=U[B].sum(axis=0);x=val(V)
            for i in range(2500):
                r=rng.randrange(t);b=rng.randrange(1,n)
                T=V+U[b]-U[B[r]];y=val(T)
                if y<=x or rng.random()<np.exp(np.clip(np.log(x/y)/(.01+.06*(1-i/2500)),-100,0)):
                    V=T;B[r]=b;x=y
                if x<best[0]:best=x,tuple(B)
    v=(best[0]/3**d/.75**t)**(1/d)
    print(f"d={d} t={t} {'exact' if exact else 'gauge search'} normalized root {v:.12f}; {best[1]}",flush=True)

for d in (2,3):
    for t in range(1,2*d+3):stats(d,t,True)
for d in (4,5,6,7,8):
    for t in (d-1,d,d+1,2*d-1,2*d,2*d+1,3*d):stats(d,t,False)
