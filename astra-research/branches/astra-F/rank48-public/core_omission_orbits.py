#!/usr/bin/env python3
"""Orbit representatives of omitted projected core pairs via the eight checked transports."""
from pathlib import Path
import itertools,json
D=Path(__file__).resolve().parent
def mix(U,x):
    r=0
    for i,v in enumerate(U):
        if x>>i&1:r^=v
    return r
def lo(f):return sum((x&1)<<i for i,x in enumerate(f))
def cores(s):
    v=json.loads((D/(s+'_core_boundary.json')).read_text())['core_terms']
    return [(lo(a),lo(b)) for a,b,c in v]
if __name__=='__main__':
    Q=json.loads((D/'201_to_canonical_ambient_binary_transports.json').read_text())
    A=cores('4x4x4_48_201');B=cores('4x4x4_48_canonical');X=[]
    for z in Q['transports']:
        if not z['matches_projected_AB_pairs']:continue
        L,R,C=z['induced']
        p=tuple(B.index((mix(L,a<<2)>>2,mix(R,b<<2)>>2)) for a,b in A)
        X.append(p)
    assert len(X)==8
    inv0=[X[0].index(i) for i in range(len(X[0]))]
    G={tuple(inv0[j] for j in p) for p in X}
    assert len(G)==8
    assert {tuple(i[j] for j in p) for i,p in itertools.product(G,G)}==G
    out=[]
    for k in (1,2,3,4):
        pairs=set(itertools.combinations(range(14),k));orbits=[]
        while pairs:
            v=min(pairs);U={tuple(sorted(g[i] for i in v)) for g in G};assert U<=pairs
            orbits.append(sorted(U));pairs-=U
        print('omitting',k,'from all',sum(map(len,orbits)),'to reps',len(orbits))
        out.append({'omitted':k,'reps':[u[0] for u in orbits],'orbits_members':orbits})
    (D/'201_core_projected_pair_omission_orbits.json').write_text(json.dumps({'symmetry_count':len(G),'induced_group_permutations':sorted(G),'cases':out},indent=2)+'\n')
