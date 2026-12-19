from pathlib import Path
import json
from binary425_D114_pair_span_exact_hyperplanes import *
A=Path('binary425-D115-one-extra-coset-results.json')
for i,r in enumerate(json.loads(A.read_bytes())['pool']):
    X=r['target_coords'];R=r['inside_coords'];T=canon_basis(X);Q=canon_basis(rem(T,1<<j)for j in range(33));B=cols_with_reps(list(Q.values()));assert len(B)==13
    def q(x):return rep(B,rem(T,x))
    U=[(x,q(x)) for x in R]
    V=sorted(r['productive_cosets'],key=lambda x:-len(x['rows']))
    out=[f'{len(X)} {len(U)} {len(V)}']
    out+=list(map(str,X))
    out += [f'{x} {b}' for x,b in U]
    for g,v in enumerate(V):
        out.append(f"{g} {len(v['rows'])}")
        out += [f'{a} {b} {x} {q(x)}' for a,b,x in v['rows']]
    Path(f'binary425-D115-extension-seed{i}.txt').write_text('\n'.join(out)+'\n')
