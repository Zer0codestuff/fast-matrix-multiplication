#!/usr/bin/env python3
"""Independent fiber-word replay of the fixed binary 17-product upper."""
from functools import reduce
from itertools import product
import json
from hashlib import sha256
from pathlib import Path
from operator import xor
def read(p,pin):
    b=Path(p).read_bytes()
    assert sha256(b).hexdigest()==pin
    return json.loads(b)
pin='b4423801c730fa13187dd491f96914d88b62eca29da04ea178e949601a5896cd'
F=read('../astra-F/f428-replay/verify_F428_D961_rank17.json',pin)
pin2='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
D=read('verify-D961-DPS48-universal-binary-residual.json',pin2)
cats=[[(i,j,k)for i,j,k in D['binary_concise_support']],
      [(i//256,i//16%16,i%16)for i,v in D['full_integral_nonzero_residual']if v&1]]
dim={}
for m,W,S in zip([8,16],[F['binary_slot_factors'],F['ambient_binary_slot_factors']],cats):
    assert len({tuple(v)for v in W})==len(W)==17
    assert all(len(v)==3 and all(0<u<1<<m for u in v)for v in W)
    for a in range(3):
        b,c=(a+1)%3,(a+2)%3
        target={}
        for x in S:target[x[b],x[c]]=target.get((x[b],x[c]),0)|(1<<x[a])
        A=[[sum(1<<l for l,w in enumerate(W)if (w[d]>>i)&1)for i in range(m)] for d in (b,c)]
        def fold(bit_mask):
            return reduce(xor,(v[a]for l,v in enumerate(W)if bit_mask>>l&1),0)
        assert all(fold(A[0][i]&A[1][j])==target.get((i,j),0)for i,j in product(range(m),repeat=2))
    dim[m]=dict(coefficients=3*m**3,nonzeros=len(S))
L=D['binary_concise_axes']
for full,short in zip(F['ambient_binary_slot_factors'],F['binary_slot_factors']):
    assert [sum((u>>j&1)<<i for i,j in enumerate(axis))for u,axis in zip(full,L)]==short
out=dict(source_pin=pin2,witness_pin=pin,active=17,checks=dim,scope='upper only, F424 independent proof lower')
b=json.dumps(out,indent=2)+'\n';Path('verify-D1105-F428-binary-rank17-upper.json').write_text(b)
print(sha256(b.encode()).hexdigest(),out)
