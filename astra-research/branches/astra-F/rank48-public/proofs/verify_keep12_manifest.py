#!/usr/bin/env python3
"""Check all archived verified orbit reps, coverage, and input/proof digests."""
from itertools import combinations
from pathlib import Path
import gzip,hashlib,json
P=Path(__file__).resolve().parent
D=P.parent
R=json.loads((D/'201_core_projected_pair_omission_orbits.json').read_text())
G=R['induced_group_permutations'];O=R['cases'][1]
assert O['omitted']==2 and len(O['orbits_members'])==21
assert len(G)==8 and all(sorted(p)==list(range(14)) for p in G)
seen=set();out=[]
def digest(p):
    h=hashlib.sha256()
    with gzip.open(p,'rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
for L in O['orbits_members']:
    a,b=L[0]
    I={tuple(sorted([g[a],g[b]])) for g in G}
    assert I==set(map(tuple,L)) and not seen.intersection(I)
    seen.update(I);verified=[]
    for a,b in sorted(I):
        n=f'4x4x4_48_201_binary_rank16_sat_keep12_omit{a}-{b}'
        J=P/(n+'.check.log')
        if not J.exists() or 's VERIFIED' not in J.read_text():continue
        X=json.loads((D/(n+'_plant0.json')).read_text())
        assert X['result'] is False and len(X['frozen_projected_pairs'])==12
        W=X['unsat_proof']
        for k in ('cnf','drat'):assert W[k+'_sha256']==digest(P/(n+'.'+k+'.gz'))
        verified.append([a,b])
    assert verified,tuple(L)
    out.append({'size':len(I),'verified_representatives':verified})
assert seen==set(combinations(range(14),2))
R={'verified_orbit_count':len(out),'covered_omissions':len(seen),'rows':out}
(P/'keep12_verified_manifest.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
print('verified 21 orbits covering all 91 omissions; all registered input/proof digests match')
