#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from collections import Counter
import json
from hashlib import sha256
import numpy as np
from verify_D873_DPS48_full_tangent import mod
def tw(x):
    A=((1<<4416)-1)//3
    return ((x&A)<<1)^((x&~A)>>1)^(x&~A)
P={}
for l in Path('D1143-minimum-support-size12.log').read_text().splitlines():
 v=l.split()
 if v[0]=='counterexample_ambient':
    assert v[1]=='12';x=int(v[3])+(int(v[4])<<64)
 elif v[-1]=='0': P[int(v[0])]=x
V=np.loadtxt('D1140-exact-split-rays.in',dtype=np.int64).reshape(2,3,4,48,16)
O=[]
with Path('D1138-sector-tangent-kernels.out').open() as f:
 for s in range(64):
    i,r,n=map(int,f.readline().split());assert i==s
    K=[sum(q<<(64*j)for j,q in enumerate(map(int,f.readline().split())))for _ in range(n)]
    if s not in P:continue
    x=P[s];t=0
    for j,k in enumerate(K):
        q=x>>(2*j)&3
        if q&1:t^=k
        if q&2:t^=tw(k)
    W=[i for i in range(48)if t>>(92*i)&((1<<92)-1)]
    assert len(W)==12
    a,b,c=s//16,s//4%4,s%4
    N=[]
    for p,j in [(13,0),(109,1)]:
        M=[V[j,0,a],V[j,1,b],V[j,2,c]]
        R=[]
        for h in W:
            Y=[M[j][h]for j in range(3)]
            u,v=np.flatnonzero(Y[1])[0],np.flatnonzero(Y[2])[0]
            for z in range(16):
               A=np.zeros((16,16,16),np.int64);A[z,:,:]=np.outer(Y[1],Y[2]);R.append(A.reshape(-1))
               if z!=u:
                  A=np.zeros((16,16,16),np.int64);A[:,z,:]=np.outer(Y[0],Y[2]);R.append(A.reshape(-1))
               if z!=v:
                  A=np.zeros((16,16,16),np.int64);A[:,:,z]=np.outer(Y[0],Y[1]);R.append(A.reshape(-1))
        assert len(R)==552
        N.append(mod(np.array(R)%p,p).rank())
    print(s,W,N,flush=True);O.append(dict(s=s,W=W,prime_ranks=N))
d=dict(rows=O,ranks=Counter(max(o['prime_ranks'])for o in O))
p=Path('scout-D1145-DPS48-twelve-minimum-tangent-support-split-primes.json')
s=json.dumps(d,separators=(',',':'))+'\n';p.write_text(s)
print(d['ranks'],sha256(s.encode()).hexdigest())
