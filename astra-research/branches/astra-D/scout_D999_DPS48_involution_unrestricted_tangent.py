#!/usr/bin/env python3
"""Check whether the persistent involution is trivial on the entire ten-dimensional quotient."""
from pathlib import Path
import numpy as np,json
from verify_D873_DPS48_full_tangent import raw,mod,gauge
from scout_D913_DPS48_profile_symmetry_tangent import rat,inv
p=1009
T,ds,_=raw();G=gauge(T);L,n=mod(G%p,p).rref();G=np.array(L.tolist(),np.int64)[:n];assert n==141
J=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_bytes())['tangent_basis']
X=np.zeros((10,2304),np.int64)
for j,L in enumerate(J):
 for i,v in L:X[j,i]=v
Q=np.vstack((G,X))%p
L,n=mod(Q,p).rref();assert n==151
I=[next(i for i in range(2304)if L[j,i])for j in range(151)]
K=mod(Q[:,I],p).inv()
def get(f):
 A=json.loads(Path(f).read_bytes());g=np.array([[rat(x)for x in m]for m in A['physical_gauges']]).reshape(3,4,4)
 q=A['term_permutation'];rr=np.array([[rat(x)for x in R]for R in A['atom_factor_ratios']])
 return g,q,rr
A,h,r0=get(sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))[0])
F,q,r1=get('scout-D882-DPS48-axis-reflection-25.json')
s=[1,0,2];Q0=[F[a]@inv(A[(s[a]+1)%3]).T%p for a in range(3)]
rr=np.array([r0[i,s]*r1[h[i]]%p for i in range(48)])
pp=[q[h[i]]for i in range(48)]
X0=X.reshape(10,48,3,4,4)
Y=np.zeros_like(X0)
for a in range(3):
 H0=np.array([pow(int(r[a]),-1,p)for r in rr]).reshape(1,-1,1,1)
 Y[:,pp,a]=Q0[a]@X0[:,:,a]@inv(Q0[(a+1)%3])*H0%p
V=Y.reshape(10,2304)
M=np.array((mod(V[:,I],p)*K).tolist(),np.int64)
assert not np.any((M@Q-V)%p)
B=M[:,141:]
assert not np.any((B@B-np.eye(10,dtype=np.int64))%p)
n=mod((B-np.eye(10,dtype=np.int64))%p,p).rank()
print('unrestricted essential tangent fixed rank',10-n,'negative',n,flush=True)
Path('scout-D999-DPS48-involution-unrestricted-tangent.json').write_text(json.dumps(dict(prime=p,restricted_rank_profile_essential=7,unrestricted_fixed=10-n,unrestricted_anti=n,action=B.tolist()),indent=2)+'\n')
