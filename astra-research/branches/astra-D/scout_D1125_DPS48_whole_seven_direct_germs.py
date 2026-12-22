#!/usr/bin/env python3
"""Check residual 7-leaf cohorts with no F4-certified fully direct mode."""
from pathlib import Path
from math import comb
from hashlib import sha256
from collections import Counter
import json
import numpy as np
from verify_D873_DPS48_full_tangent import mod
G=np.loadtxt('D1048-planes.in',np.int64).ravel().reshape(3,48,4,64)
V=np.memmap('D1114-F4-direct-seven-flags.bin',dtype=np.uint8,mode='r')
def unrank(v,k):
    L=[];n=47
    for j in range(k,0,-1):
        while comb(n,j)>v:n-=1
        L.append(n);v-=comb(n,j);n-=1
    assert v==0
    return tuple(reversed(L))
W=[];fog=[]
for r in np.flatnonzero(V==0):
    K=unrank(int(r),7)
    R=[]
    for a in range(3):
        U=G[a,list(K)].reshape(28,64)
        A,n=mod(U%251,251).rref()
        R.append(n)
        if n==28:
            k=[int(np.flatnonzero(x)[0])for x in np.array(A.entries()).reshape(28,64)]
            dt=int(mod(U[:,k]%251,251).det());assert dt
            W.append(dict(S=K,axis=a,cols=k,det=dt));break
    else:fog.append(dict(S=K,ranks=R))
D=dict(remaining_after_F4=len(W)+len(fog),exact_rational_direct_witnesses=W,all_mod251_deficient=fog,
       deficient_histogram=[(k,v)for k,v in sorted(Counter(tuple(x['ranks'])for x in fog).items())])
s=json.dumps(D,separators=(',',':'))+'\n'
Path('scout-D1125-DPS48-whole-seven-direct-germs.json').write_text(s)
print('extra direct',len(W),'unresolved',len(fog),'ranks hist',D['deficient_histogram'],'SHA',sha256(s.encode()).hexdigest())
