#!/usr/bin/env python3
"""Replay the published modulo-two 47-term seed and its three ray banks."""
from collections import Counter
from itertools import product
import hashlib
import json
from pathlib import Path
BASE=Path(__file__).resolve().parents[2]
D=json.loads((BASE/'ultra4-square-pole-escape'/'toric-support.json').read_text())
M=next(x['terms'] for x in D if x['name']=='AT47')
assert len(M)==47 and all(all(q for q in t) for t in M)
assert [len(set(v)) for v in zip(*M)]==[47]*3
A=Counter()
for row in M:
    for i,j,k in product(*[[i for i in range(16) if v>>i&1] for v in row]):A[i,j,k]+=1
T={(4*i+j,4*j+k,4*k+i) for i,j,k in product(range(4),repeat=3)}
assert all(A.get(q,0)%2==int(q in T) for q in product(range(16),repeat=3))
S={2**a*3**b for a in range(8) for b in range(6)}
assert all(min(abs(r-s) for s in S)>=2 for r in (14,20,21,22))
print(json.dumps(dict(brent_coefficients=4096,terms=47,distinct_rays_each_leg=[47]*3,
  matrix_side=4,guard_ranks_avoiding_background=[14,20,21,22],
  source_mask_sha256=hashlib.sha256(repr(M).encode()).hexdigest()),sort_keys=True,separators=(',',':')))
