#!/usr/bin/env python3
"""Second-order obstruction to the unique excess twelve-leaf pure-sector tangent."""
from itertools import product
from pathlib import Path
import numpy as np
from hashlib import sha256
import json
from verify_D873_DPS48_full_tangent import mod
src=Path('scout_D1133_DPS48_split_tenth_packet_tangent.py').read_text()
exec(src[:src.index("D=json.loads")])
q=Path('verify-D1146-DPS48-twelve-leaf-exact-tangent-relations.json')
T=json.loads(q.read_text());W=T['W'];O=T['results']
assert len(W)==12 and len(O)==16
P=65521;z=next(x for x in range(P)if (x*x-x+1)%P==0)
ev=lambda x:(int(x[0])+z*int(x[1]))%P
F=np.array([[[[ev(z)for z in ray]for ray in Q]for Q in R]for R in V],np.int64)
G=[]
def full_rays(r):
    s=r['i']
    se=(s//16,s//4%4,s%4)
    Ast=np.stack([F[a,W,se[a]]for a in range(3)],axis=1)
    Dst=np.zeros_like(Ast)
    for h,a,j,u,v in r['terms']:
        Dst[W.index(h),a,j]=(u+z*v)%P
    return Ast,Dst
for r in O:
    H,X=full_rays(r)
    J=[]
    for h in range(12):
      Y=H[h]
      for a,j in product(range(3),range(16)):
        L=[Y[b]for b in range(3)if b!=a]
        if a and j==next(k for k,i in enumerate(Y[a])if i):continue
        R=np.zeros((16,16,16),np.int64)
        q0=[slice(None)]*3;q0[a]=j;R[tuple(q0)]=np.outer(*L)
        J.append(R.reshape(-1)%P)
    J=np.array(J)
    def ten(z):return np.einsum('i,j,k->ijk',*z).reshape(-1)%P
    assert not np.any(sum(ten([X[h,a]if a==b else H[h,a]for a in range(3)])for h,b in product(range(12),range(3)))%P)
    Q=np.array([sum(ten([H[h,a]if a==b else X[h,a]for a in range(3)])for b in range(3))%P for h in range(12)])
    M=np.concatenate([J,Q],axis=0)
    L,k=mod(M.T,P).nullspace()
    assert k>=1
    Z=np.array([[int(L[j,i])for j in range(552,564)]for i in range(k)],np.int64)
    s=mod(Z,P).rank()
    assert s==k-1
    print(r['i'],'cokernel rank',12-s,'relations',s,flush=True)
    G.append(dict(i=r['i'],cokernel_hessian_rank=12-s,relations=Z.tolist()))
R=dict(modulus=P,z=z,W=W,verified_per_chart=4096,source_sha=sha256(q.read_bytes()).hexdigest(),rows=G)
s=json.dumps(R,separators=(',',':'))+'\n';Path('scout-D1150-DPS48-twelve-pure-sector-second-order.json').write_text(s)
print(sha256(s.encode()).hexdigest())
