#!/usr/bin/env python3
"""Second compound of the saturated inverse dyad subspace."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement
from hashlib import sha256
import numpy as np
from verify_D873_DPS48_full_tangent import mod
import json
P=65521
p=Path('scout-D1166-DPS48-twelve-koszul-saturated-inverse.json')
D=json.loads(p.read_text()); X=[]
for q in D:
 N=np.array(q['rank_one_support_kernel'],np.int64)
 if len(N)!=8:continue
 a,b=N.shape[1:]
 J=[]
 def full(T):
  return np.stack([T[:,i,:][:,:,None]*T[:,j,:][:,None,:]for i,j in combinations(range(a),2)],1)%P
 M=full(N)
 def wedge(A,B):
  return np.stack([A[:,i,:][:,:,None]*B[:,j,:][:,None,:]for i,j in combinations(range(a),2)],1)%P
 L=list(combinations(range(b),2));u,v=np.array(L,dtype=int).T
 for i,j in combinations_with_replacement(range(len(N)),2):
    if i==j:Q=M[i]
    else:Q=wedge(N[i:i+1],N[j:j+1])[0]+wedge(N[j:j+1],N[i:i+1])[0]
    J.append((Q[:,u,v]-Q[:,v,u]).reshape(-1)%P)
 R=np.array(J)
 K,d=mod(R.T,P).nullspace()
 print(q['pr'],q['t'],'quad nullity',d,flush=True)
 X.append(dict(pair=q['pr'],chart=q['t'],rank=36-d,relations=[[int(K[j,i])for j in range(36)]for i in range(d)]))
s=json.dumps(X,separators=(',',':'))+'\n';p=Path('scout-D1167-DPS48-twelve-koszul-inverse-compound.json');p.write_text(s)
print(sha256(s.encode()).hexdigest())
