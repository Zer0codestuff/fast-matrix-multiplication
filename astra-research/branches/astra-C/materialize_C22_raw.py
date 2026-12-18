"""Persist the exact pre-dependency parent and C17-modified six-cut schemes."""
from collections import Counter
from math import comb
import gzip,json,sys
from lita_transport_bridge import move,patch
from lita_multi_cut import square,ref
from lita_exact_block_rank import BASE,OLD

if __name__=='__main__':
    z=json.load(gzip.open(OLD/'recipes.json.gz','rt'));obj=z['22x28x28_m9125_Q.txt.gz'];n=obj['n'];d=n//2
    off=16*comb(d+1,3)+12*d*(d-1)-6+52;ids=[off+x for x in (14,16,15,23,0)]
    S=square(ref,n);Q=None
    for i,st in enumerate(obj['steps'][:6],1):
        S,Q=move(S,Q,st)
        if i==2:Q=patch(S,ids)
        print(i,S.rank,None if Q is None else Q.rank,flush=True)
    assert Q is not None and S.rank==9131 and Q.rank==9130
    for label,T in [('raw',S),('patched',Q)]:
        path=BASE/f'22x28x28_m{T.rank}_{label}_C22_Q.txt.gz';T.write(path)
        with (BASE/f'C-FMM-23-C22-{label}-ids.json').open('x') as out:json.dump(list(map(int,T.ids)),out)
    p=BASE/'C-FMM-23-C22-old-relations.json'
    with p.open('x') as out:json.dump(obj['steps'][6]['reduce'],out,indent=2);out.write('\n')
