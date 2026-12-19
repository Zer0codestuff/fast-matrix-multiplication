#!/usr/bin/env python3
"""Compare the C++ ordinary Koszul batch against independent Python elimination."""
from local_koszul_bounds import *
from random import Random
if __name__=='__main__':
    P=H/'pair49_deep_removals_classified_n14_pilot2.json';F=json.loads(P.read_text())
    rng=Random(13981);L=[(d['terms'],d['rank_type']) for d in rng.sample(F,100)]
    for i in range(30):
        R=[rng.randrange(5,11) for _ in range(3)]
        L.append(([tuple(rng.randrange(1,1<<k) for k in R) for _ in range(14)],R))
    lines=[' '.join(map(str,[j,len(T),14,*R,*[v for t in T for v in t]])) for j,(T,R) in enumerate(L)]
    start=time.monotonic()
    p=subprocess.run([str(H/'local_koszul_bulk.run')],input=chr(10).join(lines)+chr(10),capture_output=True,encoding='utf-8',check=True)
    t0=time.monotonic()-start;start=time.monotonic()
    for (j,b,m,p0,r,d),(T,R) in zip((tuple(map(int,l.split())) for l in p.stdout.splitlines()),L,strict=True):
        B=threshold_bound(T,R,14)
        assert j<len(L) and (b,m,p0,d)==tuple(B[k] for k in (0,1,2,4))
        assert r==min(B[3],13*d+1)
    print('130 replays matched; C++',round(t0,3),'Python',round(time.monotonic()-start,3),flush=True)
