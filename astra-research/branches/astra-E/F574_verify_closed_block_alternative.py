#!/usr/bin/env python3
"""Exact independent 2D falsification check for the F574 finite alternative."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from collections import Counter
import json

rows = list(product([Q(0), Q(1,2), Q(1)],repeat=2))
menus = list(combinations_with_replacement(rows,2))

def positive_strict_witness(pair):
    # Normalize second coordinate to 1; four exact strict inequalities in r>0.
    lo,hi=Q(0),None
    for s,ms in enumerate(pair):
        for a,b in ms:
            a-=int(s==0)
            b-=int(s==1)
            if a>0: lo=max(lo,-b/a)
            if a<0: hi=-b/a if hi is None else min(hi,-b/a)
            if a==0 and b<=0: return None
    if hi is not None and hi<=lo: return None
    r=lo+1 if hi is None else (lo+hi)/2
    assert r>0
    assert all(a*r+b>(r,1)[s] for s,ms in enumerate(pair) for a,b in ms)
    return r

def exact_block(pair):
    for s,ms in enumerate(pair):
        for row in ms:
            if row[1-s]==0 and row[s]<=1:
                return ('single',row[s]==1)
    for (a,b),(c,d) in product(*pair):
        # Nonnegative 2x2 -> real eigenvalues; rho<=1 iff trace<=2 and det(I-M)>=0.
        det=(1-a)*(1-d)-b*c
        if a+d<=2 and det>=0:
            return ('both',det==0)
    return None

totals=Counter()
prefix={}
for pair in product(menus,repeat=2):
    strict=positive_strict_witness(pair)
    block=exact_block(pair)
    assert (strict is None)!=(block is None),pair
    key='strict_lower_vector' if strict is not None else f'{block[0]}_block_'+('critical' if block[1] else 'subcritical')
    totals[key]+=1
    prefix.setdefault(key,[[[str(e) for e in row] for row in menu] for menu in pair])
assert sum(totals.values())==2025
assert len(totals)==5
print(json.dumps({'exact_menu_pairs':sum(totals.values()),'histogram':dict(totals),
                  'exact_fixtures':prefix},indent=2))
