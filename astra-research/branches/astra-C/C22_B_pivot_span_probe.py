"""Can an original B dependency pivot preserve the local four-dimensional B span?"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json,sys
from pathlib import Path
from C22_pair_optimize import BASE,PRIMES,wire_read,extract,apply
from lita_exact_block_rank import dense,chart,add

f=BASE/'22x28x28_m9131_raw_C22_Q.txt.gz';shape,D=wire_read(f)
ids=json.load(open(BASE/'C-FMM-23-C22-raw-ids.json'));i0={v:i for i,v in enumerate(ids)}
import math
n=28;d=n//2;off=16*math.comb(d+1,3)+12*d*(d-1)-6+52
kern=[json.loads((BASE/f'C-FMM-23-C22-pair-kernel-p{p}.jsonl').read_text().splitlines()[0])[1] for p in PRIMES]
V=extract(D,1,kern[0],kern[1]);assert len(V)==1
R=[]
for which in ('five','whole_boundary','border_and_neighbors'):
    if which=='five':J=[i0[off+t] for t in (14,16,15,23,0)]
    elif which=='whole_boundary':J=[i0[j] for j in range(off,off+26) if j in i0]
    else:J=[i0[j] for j in range(off-26,off+52) if j in i0]
    rows=[dense(D[j][2]) for j in J];B,C=chart(rows);support=set().union(*(set(d.keys()) for d in B));pivs=[min(z) for z in B]
    covered=[]
    for i in V[0]:
        u=dense(D[i][2]);
        if not set(u).issubset(support):continue
        for j,w in zip(pivs,B):
            v=u.get(j,0)
            if v:add(u,w,-v)
        if not u:covered.append(i)
    R.append(dict(mode=which,rank=len(B),local_original_ids=[ids[j] for j in J],pivots_local=[ids[i] for i in covered if i in J],pivots_external=[ids[i] for i in covered if i not in J]))
    print(R[-1],flush=True)
with (BASE/'C-FMM-23-B-pivot-local-span.json').open('x') as q:json.dump(R,q,indent=2);q.write('\n')
