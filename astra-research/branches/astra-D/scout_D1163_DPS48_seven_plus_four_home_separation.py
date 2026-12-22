#!/usr/bin/env python3
"""Seven-plus-four separated refactor criterion on exceptional five-leaf masks."""
from pathlib import Path
from collections import Counter
import json
from hashlib import sha256
import numpy as np
from verify_D873_DPS48_full_tangent import mod
G=np.loadtxt('D1048-planes.in',np.int64).reshape(3,48,4,64)
Bad={}
for l in Path('D1061-macro6.out').read_text().splitlines():
 a,d,m=map(int,l.split())
 if d==5:Bad.setdefault(m,[]).append(a)
X=[];H=Counter()
for m,L in sorted(Bad.items()):
 if len(L)==1:continue
 assert len(L)==2
 A=[i for i in range(48)if m>>i&1]
 for h in A:
    C=[j for j in A if j!=h]
    Q=[]
    for a in range(3):
      k=int(mod(G[a,A].reshape(20,64)%251,251).rank())
      l=int(mod(G[a,C].reshape(16,64)%251,251).rank())
      if l==16:ep=(k==20)
      else:
        # Exact characteristic-zero rank on just this small exception.
        from flint import fmpz_mat
        R=fmpz_mat(16,64,G[a,C].reshape(-1).tolist()).rank()
        ep=(k>=R+4)
      Q.append((a,k,l,ep))
    c=sum(e for a,k,l,e in Q)
    H[c]+=1;X.append(dict(m=m,h=h,checks=Q,num_home_disjoint_modes=c))
print(H)
R=dict(hist=H,rows=X)
s=json.dumps(R,separators=(',',':'))+'\n';Path('scout-D1163-DPS48-seven-plus-four-home-separation.json').write_text(s)
print(sha256(s.encode()).hexdigest())
