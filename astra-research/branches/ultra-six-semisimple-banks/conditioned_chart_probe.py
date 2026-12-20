#!/usr/bin/env python3
"""Read-only protected-row ranks on saved matched exact square charts."""
import json
from spectral_atlas import *
P={'7x7x7_m248_Z_standalone.fmm':OUT.parent/'ultra1-square-seven/seam-round','9x9x9_m486_ZT.json':OUT.parent/'ultra-three-square-composition'}
for l in (OUT/'spectral-atlas.jsonl').read_text().splitlines():
    z=json.loads(l)
    if 'witness'not in z:continue
    d,T=load(P[z['source']]/z['source']);n=z['n'];g=d[1]-n
    for k in z['shorten']:d,T=shorten(d,T,0,k)
    X=data(d,n,g,T,z['core']);R=[[],[]];b=both=za=zc=0
    for (a0,a1),(b0,b1),(c0,c1) in zip(*X):
        if not any(b1):b+=1;continue
        if not any(a1)and not any(c1):both+=1;continue
        if not any(a1):R[0].append(a0);za+=1
        if not any(c1):R[1].append(c0);zc+=1
    dims=tuple(map(ind,R));assert sum(dims)>n*g
    print(json.dumps(dict(witness=z['witness'],literal=z['literal'],replay_rank=z['rank'],b_core_zero=b,a_only=za,c_only=zc,both=both,protected_rank=dims,one_bank_caps=[n,n*(g-1)],every_bank_split_total_cap=n*g),sort_keys=True),flush=True)
