#!/usr/bin/env python3
"""Compute exact C-ranks and all 3-flats of rank at least ten, with parity/visibility cut."""
from residual_release4_rank20_pencil_sat import prepare,D
from residual_structure import rank,xor_words
from itertools import combinations
from collections import Counter
import sys,json

def main(n='4x4x4_48_201'):
    _,I,_,(a,b,c),Q,_=prepare(n);B=[tuple(sum(Q[(i*b+j)*c+k]<<j for j in range(b)) for i in range(a)) for k in range(c)]
    ranks=[rank([xor_words(B[k][i] for k in range(c) if q>>k&1) for i in range(a)]) for q in range(1<<c)]
    H=[q for q in range(1<<c) if ranks[q]>=10];hs=set(H);full=[q for q in H if ranks[q]==11];P=set()
    for x,y in combinations(H,2):
        u=x^y
        if u not in hs or u<y:continue
        for z in H:
            if z<=x or z in (y,u):continue
            R=(x,y,u,z,z^x,z^y,z^u)
            if set(R)<=hs:P.add(tuple(sorted(R)))
    P=sorted(P)
    clauses=[q for q in range(1,1<<c) if all(any((q&x).bit_count()%2 for x in plane) for plane in P)]
    inc=Counter(sum(q in h for h in P) for q in H)
    print('full rank masks',full,'sum of full rank masks',ranks[full[0]^full[1]],'plane count',len(P),'plane with full rank',sum(any(q in p for q in full) for p in P),'direction incidence',sorted(inc.items()),'feasible directions if no light slice',len(clauses),flush=True)
    (D/(n+'_release4_high_rank_c_planes.json')).write_text(json.dumps({'released':I,'ranks':ranks,'planes':P,'full_rank_masks':full,'no_light_chart_C_allowed':clauses},separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
