"""Exact threshold policy versus optimized DP on many dyadic shapes."""
from functools import lru_cache
import hashlib, json

def B(a,b,z):
    x,y=max(a,b),min(a,b)
    u=min(x//3,y,z)
    return 28**u * 2**(x+y+z-5*u)

@lru_cache(None)
def dynamic(a,b,z):
    if b<a:return dynamic(b,a,z)
    q=B(a,b,z)
    if a>=3 and z>=1:
        q=min(q,28*(dynamic(a-3,b-2,z-1)+dynamic(a-2,b-3,z-1)))
    return q

@lru_cache(None)
def policy(a,b,z):
    if b<a:return policy(b,a,z)
    if a>=3 and z>=1 and b-3*a<=-4:
        return 28*(policy(a-3,b-2,z-1)+policy(a-2,b-3,z-1))
    return B(a,b,z)

h=hashlib.sha256()
cases=continue_cases=strict_actions=0
for a in range(61):
    for b in range(a,61):
        for z in range(61):
            q=policy(a,b,z)
            assert q==dynamic(a,b,z)
            cases+=1
            continue_cases += a>=3 and z>=1 and b-3*a<=-4
            strict_actions += q<B(a,b,z)
            h.update(f"{a},{b},{z}:{q}\n".encode())
print(json.dumps({"cases":cases,"continuation_states":continue_cases,
 "strict_gain_over_immediate_B":strict_actions,"sha256":h.hexdigest()},sort_keys=True))
