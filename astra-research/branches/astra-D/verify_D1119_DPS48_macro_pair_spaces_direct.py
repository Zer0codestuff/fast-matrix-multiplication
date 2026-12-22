#!/usr/bin/env python3
"""Check directness of all 48 entire opposite-leg product support subspaces."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import json
import numpy as np
from verify_D873_DPS48_full_tangent import mod
G=np.loadtxt('D1048-planes.in',np.int64).ravel().reshape(3,48,4,64)
P=251;O=[]
for a,b in combinations(range(3),2):
    Q=(G[a,:,:,None,:,None]*G[b,:,None,:,None,:]).reshape(48*16,64**2)
    U,r=mod(Q%P,P).rref()
    assert r==48*16,(a,b,r)
    U=np.array(U.entries(),np.int64).reshape(Q.shape)
    idx=[int(np.flatnonzero(row)[0])for row in U]
    z=int(mod(Q[:,idx]%P,P).det());assert z
    O.append(dict(modes=[a,b],rank=r,pivot_columns=idx,det_residue=z))
s=json.dumps(dict(prime=P,input_sha=sha256(Path('D1048-planes.in').read_bytes()).hexdigest(),pair_space_witnesses=O),separators=(',',':'))+'\n'
Path('verify-D1119-DPS48-macro-pair-spaces-direct.json').write_text(s)
print([(r['modes'],r['rank'],r['det_residue'])for r in O],sha256(s.encode()).hexdigest())
