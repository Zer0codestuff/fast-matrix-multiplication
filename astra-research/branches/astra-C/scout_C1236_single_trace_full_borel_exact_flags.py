#!/usr/bin/env python3
"""Full parabolic C1235 single-width trace rank11: exact profiles and fast pair Hilbert."""
import json
from pathlib import Path
from collections import defaultdict,Counter
from scout_C1235_single_trace_full_parabolic_borel import FullSingle,C
from scout_C1204_trace_mask_weightwise_quotient_caps import test
from scout_C1215_two_masks_triple_prolongation import P
from scout_C1212_two_ranktwo_masks_pair_apolar_hilbert import series

if __name__=='__main__':
    M=FullSingle(C.Field(0));L=[M.envelopes(*q)[0] for q in C.PAIRS]
    known=test(M,11)['surviving'];r=11
    pair={}
    for m,s in enumerate(C.PAIRS):
        Q=sorted({z['ijk'[m]] for z in known})
        for i in Q:
            pair[m,i]=series(M,s,L[m][i]['basis'],3,1009)
    out=[];counter=Counter()
    for z in known:
        key=tuple(z[k] for k in 'ijk')
        hits=[(i,e) for i in range(3) for e in pair[i,key[i]] if e[-1]<r]
        if hits:
            counter['pair']+=1
            continue
        U,Y=P.exactE(M,L,z);pre=P.cap_from_footprints(M,U,Y)
        Z=[]
        for al in P.allocs(Y,P.baseline_caps(M,U,Y,pre),r):
            fail,G,free=P.contact(M,U,Y,al,pre)
            if fail:
                counter[fail]+=1
                continue
            Z.append(dict(al=list(al.items()),free=free,upper=sum(len(a) for a in G.values())))
        print(key,[len(u['basis']) for u in U],len(Z),[len(x['free']) for x in Z],flush=True)
        if Z:out.append(dict(case=z,flags=Z))
    print("counts",len(known),len(out),counter,flush=True)
    Path('C-FMM-1236-WIDTH4-SINGLE-TRACE-FULL-BOREL-EXACT-FLAGS.json').write_text(json.dumps(dict(caps=len(known),stat=dict(counter),pair=[(k,v) for k,v in pair.items()],survivors=out),indent=2)+'\n')
