#!/usr/bin/env python3
'''Certified binning of release-five cores under all 1152 ambient/mode transports.'''
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent

def main(n='4x4x4_48_201'):
    def rd(q):return json.loads((D/(n+q+'.json')).read_text())
    p=rd('_frozen_anchor_peeling_upto5');F={tuple(q) for q in p['checked'][4]['fully_unpeeled_subsets']}
    assert len(F)==768
    L=dict(zip(p['frozen_ids'],p['label_triples']))
    G=[{int(k):v for k,v in g['anchor_permutation'].items()} for h in rd('_ambient_mode_permutation_transports')['mode_transports'] for g in h['preserve_frozen_transports']]
    assert len(G)==1152
    O=[]
    while F:
        q=min(F);A={tuple(sorted(g[x] for x in q)) for g in G};assert A<=F;F-=A
        R=tuple(len({L[i][m] for i in q}) for m in range(3));O.append({'representative':q,'size':len(A),'quotient_dims':R,'members':sorted(A)})
        print(q,len(A),R)
    (D/(n+'_release5_binary_orbits.json')).write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
