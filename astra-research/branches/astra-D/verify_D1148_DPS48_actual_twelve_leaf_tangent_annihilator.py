#!/usr/bin/env python3
"""Intersect the exact 12-leaf native tangent code with the actual base Strassen pair spaces."""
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
src=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
D=json.loads(src.read_text())
assert D['denominator']==1
U=np.array(D['term_factors'],np.int64).reshape(48,7,3,4,2,4,2).transpose(0,1,2,3,5,4,6).reshape(48,7,3,16,2,2)%P
Cs=np.zeros((48,7,3,4),np.int64)
for a in range(3):
    l,r=(list(map(list,zip(*S))),list(map(list,zip(*A)))) if a<2 else (A,S)
    L=np.array([[ev(v)for v in row]for row in l],np.int64)
    R=np.array([[ev(v)for v in row]for row in r],np.int64)
    Y=(L@U[:,:,a]@R)%P
    Y=Y.reshape(48,7,16,4).transpose(0,1,3,2)
    for h in W:
      for s in range(4):
        ray=F[a,h,s]
        j=next(j for j,v in enumerate(ray)if v)
        M=Y[h,:,s,j]*pow(int(ray[j]),-1,P)%P
        assert np.array_equal((M[:,None]*ray[None,:])%P,Y[h,:,s])
        Cs[h,:,a,s]=M
co=np.zeros((16,12,3,16),np.int64)
se=[]
for i,r in enumerate(O):
    t=r['i'];se.append((t//16,t//4%4,t%4))
    for h,a,j,u,v in r['terms']:
        co[i,W.index(h),a,j]=(u+z*v)%P
M=[];rv=[]
for k,h in enumerate(W):
    for a in range(3):
        ii=[b for b in range(3)if b!=a]
        H=np.einsum('ti,tj->tij',Cs[h,:,ii[0]],Cs[h,:,ii[1]])%P
        C,n=mod(H.reshape(7,16),P).nullspace()
        assert n==9,(k,a)
        C=np.array([[int(C[i,j])for i in range(16)]for j in range(9)],np.int64)
        for t in range(4):
            u=F[a,h,t];j=next(j for j,v in enumerate(u)if v)
            W0=np.eye(16,dtype=np.int64)
            W0[:,j]-=u*pow(int(u[j]),-1,P)%P
            assert not np.any(W0@u%P)
            L=np.zeros((16,16,9),np.int64)
            for i,s in enumerate(se):
                if s[a]!=t:continue
                col=4*s[ii[0]]+s[ii[1]]
                L[i]=((W0@co[i,k,a])%P)[:,None]*C[:,col][None,:]%P
            M.append(L.reshape(16,-1).T)
            rv.extend([(h,a,t,k0,k1)for k0 in range(16)for k1 in range(9)])
R=np.concatenate(M)
F0,r=mod(R,P).rref()
print('external-constraint rank',r,'columns',R.shape[1],flush=True)
cs=[next(i for i in range(16)if F0[j,i])for j in range(r)]
F1,rr=mod(R[:,cs].T,P).rref()
assert rr==r
rs=[next(i for i in range(len(R))if F1[j,i])for j in range(r)]
p=int(mod(R[np.ix_(rs,cs)],P).det());assert p
O0=dict(mode='actual standard integral strain in D1046',independent_exact_sources=[sha256(p0.read_bytes()).hexdigest()for p0 in (q,src)],
 prime=P,z=z,rows=R.shape[0],cols=16,rank=r,selected_minor=(cs,[rv[j]for j in rs],p))
s=json.dumps(O0,indent=2)+'\n';Path('verify-D1148-DPS48-actual-12-leaf-tangent-annihilator.json').write_text(s)
print(sha256(s.encode()).hexdigest())
