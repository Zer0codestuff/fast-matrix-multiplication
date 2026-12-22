#!/usr/bin/env python3
"""Double-quotient independence for all 47 external blocks simultaneously."""
import json,hashlib
from pathlib import Path
from itertools import combinations
import numpy as np
from verify_D873_DPS48_full_tangent import mod
def go():
 p=251;f=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
 Z=np.array(json.loads(f.read_text())['term_factors'],np.int64).reshape(48,7,3,64)
 W=[]
 def mx(X):return mod(X%p,p)
 for i in range(48):
  L=[]
  for a in range(3):
   H,r=mx(Z[i,:,a]).rref();assert r==4
   H=np.array(H.entries(),np.int64).reshape(7,64)[:r]
   piv=[np.flatnonzero(h)[0]for h in H];rest=[k for k in range(64)if k not in piv]
   X=Z[:,:,a]
   L.append(((X[:,:,rest]-X[:,:,piv]@H[:,rest])%p)[[j for j in range(48)if j!=i]].reshape(329,60))
  for b,c in combinations(range(3),2):
   Y=(L[b][:,:,None]*L[c][:,None,:]).reshape(329,-1);q=mx(Y).rank()
   print(i,b,c,q,flush=True)
   W.append((i,b,c,q))
  Path('scout-D1063-DPS48-all-pair-quotient.json').write_text(json.dumps(dict(source_sha=hashlib.sha256(f.read_bytes()).hexdigest(),ranks=W),indent=2)+'\n')
if __name__=='__main__':go()
