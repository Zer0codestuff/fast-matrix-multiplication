#!/usr/bin/env python3
"""Exact conventional marker atlas of fixed decompositions under every rational sandwich."""
from collections import Counter
import contextlib,io,json
from fractions import Fraction as Q
from itertools import permutations,product
from pathlib import Path
with contextlib.redirect_stdout(io.StringIO()):
    from F609_radix_lookahead_verify import ld,sq,classical
P=Path(__file__).parent
def proj(x):
    p=next(y for y in x if y)
    return tuple(Q(y)/p for y in x)
def rk1(f,b):
    if not any(f):raise ValueError('zero term')
    i,j=divmod(next(k for k,a in enumerate(f) if a),b)
    u=tuple(f[k*b+j] for k in range(b));l=tuple(f[i*b+k] for k in range(b))
    if any(f[k*b+h]*f[i*b+j]!=u[k]*l[h] for k in range(b) for h in range(b)):return None
    return proj(u),proj(l)
def hist(t,b):
    fac=[[rk1(r[g],b) for r in t] for g in range(3)]
    choice=[]
    for g in range(3):
        U={a[0] for a in fac[g] if a is not None};L={a[1] for a in fac[(g-1)%3] if a is not None}
        # In distinct marker slots the prescribed pairing is zero, not nonzero.
        choice.append([(u,l) for u,l in product(sorted(U)+[None],sorted(L)+[None])
                       if u is None or l is None or sum(a*b for a,b in zip(u,l))==0])
    H=set()
    for c in product(*choice):
        h=[0]*8
        for t in zip(*fac):
            F=0
            for g in range(3):
                if t[g]==(c[g][0],c[(g+1)%3][1]):F|=1<<(2-g)
            h[F]+=1
        H.add(tuple(h))
    # Axis relabeling or trace transposition induces one of six leg permutations.
    def remask(m,r):return sum(((m>>(2-g))&1)<<(2-r[g]) for g in range(3))
    return {tuple(h[remask(g,r)] for g in range(8)) for h in H for r in permutations(range(3))},[len(c) for c in choice]
def adapt(hs):
    import numpy as np
    H=np.array(sorted(hs),dtype=np.int16)
    M=np.array([[[h[g] if not g&q else 0 for g in range(8)] for q in range(8)] for h in H],dtype=np.int16)
    w=np.ones(8)
    for k in range(1000):
        v=np.min(M@w,axis=0);w=v/v[0]
    idx=np.argmin(M@w,axis=0)
    return dict(base=float(np.min(M@w,axis=0)[0]),weight=w.tolist(),
                policy=[H[i].tolist() for i in idx],histogram=H.tolist())
def cs(b,m):
    r=[]
    for a,B,c in product(range(b),repeat=3):
        pp=(b*a+B,b*B+c,b*c+a)
        z=sum((v==k)<<(2-g) for g,(v,k) in enumerate(zip(pp,m)))
        r.append(z)
    cc=Counter(r)
    return tuple(cc[g] for g in range(8))
out={}
for b,t,m in [(3,ld,(0,6,8)),(4,sq,(0,12,15))]:
    H,tr=hist(t,b);H.add(cs(b,m))
    out[b]=dict(shapes=tr,**adapt(H))
    print(b,tr,len(H),out[b]['base'],out[b]['weight'],out[b]['policy'],flush=True)
(P/'F611_COMPLETE_SANDWICH_MARKER_ATLAS.json').write_text(json.dumps(out,indent=1)+'\n')
