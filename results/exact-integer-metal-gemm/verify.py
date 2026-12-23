from itertools import product
from pathlib import Path
import json
s=json.loads(Path('measurements.json').read_text())
assert s['live_mismatches']==0 and s['live_verified_calls']==7*(4+3)*6*2
assert s['live_verified_entries']==7*6*2*sum(m*n for m,n in [
 (1024,1024),(2048,2048),(3072,3072),(4096,256),(1024,1024),(2048,2048),(4096,4096)])
assert s['independent_run']['entries']==30*2048**2 and not s['independent_run']['mismatches']
for _,_,p in s['pairs']:
    for a,b in p: assert 0<a<=.8*b
for T in range(1,33):
    R=T+2
    for v in range(T*R+1):
        q,r=divmod(v,T+1)
        assert 0<=q<=T and 0<=r<=T and -T<=r-q<=T
        assert r-q+R*q==v
    if T<=12:
        for a,b in product(range(-T*R,T*R+1),repeat=2):
            q,r=divmod(abs(a),T+1);p,t=divmod(abs(b),T+1)
            sa,sb=(1 if a>=0 else -1),(1 if b>=0 else -1)
            low=(r-q)*(t-p);high=q*p;sumprod=r*t
            assert sa*sb*(low+R*(sumprod-low-high)+R*R*high)==a*b
assert 512*181**2<=2**24 and 181*183>=32768
print("Exact integer format and archived aggregate checks passed.")
