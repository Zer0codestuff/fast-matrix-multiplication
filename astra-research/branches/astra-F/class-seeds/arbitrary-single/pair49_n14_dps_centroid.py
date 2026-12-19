#!/usr/bin/env python3
"""Exact direct-sum spectra of the final surviving DPS201 radius-14 residuals."""
from strassen_nested_7_n13_blocks import *
import sys

def main():
    F=json.loads((H/'pair49_deep_removals_classified_n14.json').read_text());K=json.loads((H/'pair49_n14_checkpoint.json').read_text())
    J=set(K['proved_masks']);out=[]
    for i,d in enumerate(F):
        if sys.argv[1:] and i not in set(map(int,sys.argv[1:])):continue
        if not sys.argv[1:] and all(p in J for p in d['masks']):continue
        c,L=centroid(d);Q=[];R=d['rank_type'];T=d['terms']
        for _,r,P in L or []:
            if any(not t for t in r) or any(t==s for t,s in zip(r,R)):continue
            D=tuple(tuple((1<<j)^v for j,v in enumerate(row)) for row in P)
            if P>D:continue
            B=[]
            for k,A in enumerate((P,D)):
                X,S,W=coord([tuple(xor_words(A[m][j] for j in bits(t[m])) for m in range(3)) for t in T],R)
                B.append({'terms':X,'embedding':W,'shape':S,'lower':rank_bounds(X,S)[0],'upper':len(X)})
            for m in range(3):assert len(system_cols(x for b in B for x in b['embedding'][m]))==R[m]
            assert xor_words(rank1(*tuple(xor_words(b['embedding'][m][j] for j in bits(t[m])) for m in range(3)),R) for b in B for t in b['terms'])==xor_words(rank1(*t,R) for t in T)
            Q.append(B)
        out.append({'type':i,'shape':R,'masks':len(d['masks']),'centroid':c,'decompositions':Q})
        print(i,R,len(d['masks']),c,[[(v['shape'],v['lower'][0],v['upper']) for v in x] for x in Q],flush=True)
    (H/'pair49_n14_dps_centroid.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
if __name__=='__main__':main()
