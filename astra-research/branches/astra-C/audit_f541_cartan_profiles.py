"""Exact Cartan-profile enumeration for F541 §§2--3."""
from itertools import product
from collections import defaultdict

def profiles(rmin, max_l, hconstant, budget, min_l=0, max_r=6):
    out=defaultdict(list)
    for e in product(range(max_r+1),repeat=5):
        if not (rmin<=e[0]<=max_r and all(e[j]>=e[j+1] for j in range(4))):
            continue
        r,l=e[0],sum(e)
        if not (min_l<=l<=max_l and 5*r+l<=budget):
            continue
        cost=sum((4-j)*x for j,x in enumerate(e))
        if cost<=l+hconstant:
            out[(r,l)].append(e)
    return dict(sorted(out.items()))

base=profiles(5,13,20,40)
assert {l for r,l in base if r==6}=={6,7,10}
assert {l for r,l in base if r==5}==set(range(5,14))
print('original:',base)
for r in (5,6):
 for q in range(1,6):
    ext=profiles(r-q,22-(9+q),20-4*q,40-8*q,6-q)
    print('rho,q:',r,q,ext)
    if r==6 and q==2: assert set(ext)=={(4,4)}
    if r==6 and q>=3: assert not ext
    if r==5 and q>=4: assert not ext
    if r==5 and q==3: assert set(ext)=={(2,3),(2,6)}
