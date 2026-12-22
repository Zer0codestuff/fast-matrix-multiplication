#!/usr/bin/env python3
from pathlib import Path
import numpy as np
from math import gcd,lcm
from fractions import Fraction
from collections import Counter
import json,hashlib
H=Path(__file__).resolve().parent
def read(z,k,r):
    P=z[k+'_indptr'];I=z[k+'_indices'];N=z[k+'_numerators'];D=z[k+'_denominators']
    assert len(P)==r+1 and len(I)==len(N)==len(D)==P[-1] and np.all(D>0)
    out=[]
    for i,j in zip(P[:-1],P[1:],strict=True):
        b=D[i:j].tolist();a=N[i:j].tolist();w=lcm(*b);g=gcd(*(u*(w//v)for u,v in zip(a,b,strict=True)))
        out.append(Fraction(g,w))
    return out
R=[]
for d,r in [(19,3633),(21,4723),(23,6009),(25,7507)]:
    p=H/f'primary-{d}-rank{r}.npz';z=np.load(p,allow_pickle=False)
    A=[read(z,k,r)for k in 'uvw']
    q=Counter();first=None
    for i,t in enumerate(zip(*A,strict=True)):
        c=t[0]*t[1]*t[2];q[c.denominator]+=1
        if not first and c.denominator>1:first=[i,*map(str,t),str(c)]
    assert first
    R.append(dict(n=d,rank=r,integer_terms=q[1],nonintegral_terms=r-q[1],first=first,denominator_counts=sorted(q.items()),
          sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
          author=f'https://github.com/khoruzhii/lita/blob/1486ce42b393f689f509ecd79717f8bc98a9d57b/schemes/{d}x{d}x{d}_r{r}.npz'))
    print(d,r,q[1],first,flush=True)
f=H/'rational-primary-next.json';f.write_text(json.dumps(R,indent=2)+'\n');print(f,hashlib.sha256(f.read_bytes()).hexdigest())
