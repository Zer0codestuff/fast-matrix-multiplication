"""Exact finite integer bounds for the invariant third-width floor."""
from fractions import Fraction as Q
from functools import lru_cache
import hashlib, json

@lru_cache(None)
def unlimited(a,b):
    if b<a:return unlimited(b,a)
    u=min(a,b//3)
    v=7**u * 2**(a+b-3*u)
    return min(v,14*(unlimited(a-3,b-2)+unlimited(a-2,b-3))) if a>=3 else v

@lru_cache(None)
def dyadic(a,b,z):
    if b<a:return dyadic(b,a,z)
    stop=min(28**u * 2**(a+b+z-5*u)
             for u in [0,min(a//3,b,z),min(a,b//3,z)])
    if a>=3 and z>=1:
        stop=min(stop,28*(dyadic(a-3,b-2,z-1)+dyadic(a-2,b-3,z-1)))
    return stop

N=39
checks=lower_equal=unlimited_equal=nontrivial_gap=0
sha=hashlib.sha256()
for a in range(N+1):
    for b in range(a,N+1):
        for z in range(N+1):
            full=Q(dyadic(a,b,z),2**z)
            virt=unlimited(a,b)
            # K with the common normalization multiplied back
            # out by 2^(alpha*S); thus this is a rational number.
            floor=Q(7**z * 2**(a+b),8**z)
            assert max(virt,floor)<=full<=virt+floor
            lower_equal+=full==floor
            unlimited_equal+=full==virt
            nontrivial_gap+=full>max(virt,floor)
            checks+=1
            sha.update(f"{a},{b},{z}:{full};{virt};{floor}\n".encode())
print(json.dumps({"max_log_side":N,"cases":checks,"equals_third_floor":lower_equal,
 "equals_unlimited":unlimited_equal,"strictly_above_both":nontrivial_gap,
 "exact_triplet_stream_sha256":sha.hexdigest()},sort_keys=True))
