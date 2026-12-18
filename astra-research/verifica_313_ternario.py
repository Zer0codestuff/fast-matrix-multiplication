#!/usr/bin/env python3
"""Independent exact check of the integer 7×7×9 algorithm; standard Python."""
from pathlib import Path
import collections, hashlib, json
p = Path(__file__).parent / "branches/astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json"
raw = p.read_bytes()
s = json.loads(raw)
a, b, c = s["n"]
assert (a, b, c) == (7, 7, 9) and s["m"] == 313 and s.get("modulus") is None
U,V,W = (s[k] for k in ("u","v","w"))
assert all(len(M) == 313 for M in (U,V,W))
assert all(len(row) == n and any(row) and all(type(x) is int and abs(x) <= 1 for x in row) for M,n in ((U,a*b),(V,b*c),(W,c*a)) for row in M)
acc = collections.defaultdict(int)
for u,v,w in zip(U,V,W):
    for x,ux in ((x,q) for x,q in enumerate(u) if q):
        for y,vy in ((y,q) for y,q in enumerate(v) if q):
            for z,wz in ((z,q) for z,q in enumerate(w) if q):
                acc[x,y,z] += ux*vy*wz
target = {(i*b+j,j*c+k,k*a+i):1 for i in range(a) for j in range(b) for k in range(c)}
violations = sum(acc.get(k,0) != target.get(k,0) for k in acc.keys() | target.keys())
assert violations == 0
additions = [sum(sum(x != 0 for x in t)-1 for t in M) for M in (U,V)] + [sum(sum(x != 0 for x in col)-1 for col in zip(*W))]
assert sum(additions) == 4725
print(json.dumps({"shape":[a,b,c],"products":313,"equations":a*b*b*c*c*a,"violations":violations,"direct_additions":additions,"coefficients":"ternary coefficients {-1,0,1}","sha256":hashlib.sha256(raw).hexdigest()}, indent=2))
