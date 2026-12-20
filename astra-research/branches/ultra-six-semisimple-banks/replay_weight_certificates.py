#!/usr/bin/env python3
"""Replay the saved exact weight margins without rerunning the optimizer."""
from survival_entropy import *
P={
 '9x9x9_m486_ZT.json': OUT.parent/'ultra-three-square-composition',
 '10x10x10_m651_Z_nested-4x2x7.txt.gz': OUT.parent/'ultra-six-ten-projection',
}
for line in (OUT/'survival-entropy-atlas-v2.jsonl').read_text().splitlines():
    z=json.loads(line)
    if not z.get('strict'):continue
    f=P[z['source']]/z['source'];d,T=load(f);assert len(T)==z['source_rank'];e.verify(d,T)
    v=verify_weight_certificate(d,kit(d,T),z['weights'],Q(z['exponent']),Q(z['base']))
    assert v['strict'] and all(z[k]==v[k]for k in v)
    print(json.dumps(dict(source=f.name,equations=math.prod(x*x for x in d),margin=v['difference'],source_sha256=hashlib.sha256(f.read_bytes()).hexdigest()),sort_keys=True),flush=True)
