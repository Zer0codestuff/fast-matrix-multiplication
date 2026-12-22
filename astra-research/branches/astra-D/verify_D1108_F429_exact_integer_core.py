#!/usr/bin/env python3
"""Independent fiber-word audit of the integral D961 exceptional 17-core."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from hashlib import sha256
from collections import Counter
import json
def read(p,pin):
    b=Path(p).read_bytes()
    assert sha256(b).hexdigest()==pin
    return json.loads(b)
pin='74e72e547c81867a3f089b761ab6dd5ac1f1e86cc2272afb4fb8db8f940a058d'
D=read('../astra-F/f429-replay/verify_F429_D961_integer17_and_M4_integer49.json',pin)['slots']
pin2='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
base=read('verify-D961-DPS48-universal-binary-residual.json',pin2)
native=dict(base['full_integral_nonzero_residual'])
assert len(native)==1207 and len(D)==49
assert all(len(t)==3 and all(len(v)==16 and any(v)and all(type(x)is int for x in v)for v in t)for t in D)
assert max(abs(x)for t in D for v in t for x in v)==2
mm={256*(4*i+j)+16*(4*j+k)+(4*k+i)for i,j,k in product(range(4),repeat=3)}
for a,b,c in product(range(16),repeat=3):
    i=256*a+16*b+c
    S=[u[a]*v[b]*w[c]for u,v,w in D]
    assert sum(S[32:])==native.get(i,0)
    assert sum(S)==(i in mm)
def m4rank(v):
    H=[list(map(Fraction,v[4*i:4*i+4]))for i in range(4)]
    d=0
    for j in range(4):
        r=next((k for k in range(d,4)if H[k][j]),None)
        if r is None:continue
        H[r],H[d]=H[d],H[r]
        t=H[d][j]
        for k in range(d+1,4):
            q=H[k][j]/t
            H[k]=[x-q*y for x,y in zip(H[k],H[d])]
        d+=1
    return d
def trcyc(u,v,w):
    return sum(u[4*i+j]*v[4*j+k]*w[4*k+i]for i,j,k in product(range(4),repeat=3))
P=Counter()
for i,t in enumerate(D):
    k=tuple(m4rank(v)for v in t);P[k]+=1
    if i<32:assert k==(1,1,1) and trcyc(*t)==1
assert P[3,3,3]
s=json.dumps(dict(source_pin=pin2,witness_pin=pin,residual_checks=4096,full_M4_checks=4096,
                  absolute_coefficient_max=2,residual_support=len(native),exterior_rank1_trace1=32,
                  physical_rank_profiles=[[list(x),y]for x,y in sorted(P.items())]),indent=2)+'\n'
Path('verify-D1108-F429-exact-integer-core.json').write_text(s)
print(sha256(s.encode()).hexdigest())
