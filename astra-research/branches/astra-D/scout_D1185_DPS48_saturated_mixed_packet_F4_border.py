#!/usr/bin/env python3
"""Saturated Koszul inverse bound for the strict F4 pure crossing subtotal."""
from pathlib import Path
from itertools import product,combinations,permutations,combinations_with_replacement
from hashlib import sha256
from random import Random
import numpy as np
import json
p=Path('verify-D1183-DPS48-exact-split-12-product-arc-F4.json')
D=json.loads(p.read_bytes())
src=Path('verify_D1179_DPS48_intrinsic_stripe_compatibility_f4.py').read_text()
exec(src[src.index('EV='):src.index('Cs=np.zeros')])
T=np.zeros((16,16,16),np.int64)
for h in range(12):
 a,b,c=D['old_factor_coeffs'][3*h:3*h+3]
 for i,j,k in product(range(16),repeat=3):
    T[i,j,k]^=prod(prod(a[i],b[j]),c[k])
keep=[]
for a in range(3):
 Q=np.moveaxis(T,a,0)
 B=echel(pk(x)for x in Q.reshape(len(Q),-1).T)
 K=list(sorted(B))
 assert len(K)==8
 T=np.moveaxis(Q[K],0,a);keep.append(K)
r=Random(1159);D0=[]
U=list(combinations(range(7),3));V=list(combinations(range(7),4));VD={v:i for i,v in enumerate(V)}
for o in permutations(range(3)):
 A=T.transpose(o)
 for j0 in range(8):
    R=np.array([[r.randrange(4)for _ in range(8)]for __ in range(7)],np.int64)
    Z=np.array([[[dot(pk(q),pk(A[:,i,j]))for j in range(8)]for i in range(8)]for q in R],np.int64)
    if len(echel(pk(v)for v in R))<7:continue
    M=np.zeros((280,280),np.int64)
    for i,x in enumerate(U):
      for s in range(7):
         if s not in x:
            j=VD[tuple(sorted(x+(s,)))];M[j*8:(j+1)*8,i*8:(i+1)*8]=Z[s].T
    E=kernel((pk(q)for q in M.T),280);fc=len(echel(pk(q)for q in Z.transpose(2,0,1).reshape(8,56).T))
    k=280-len(E)
    if k>220:print('direct rank',k);break
    if k<220:print(o,j0,'Koszul rank',k,flush=True);continue
    L=[]
    for x,e in product(U,E):
        Q=[]
        for s in range(7):
           q=None if s in x else VD[tuple(sorted(x+(s,)))]
           Q.extend([0 if q is None else uq(e,8*q+u)for u in range(8)])
        L.append(pk(Q))
    K=kernel(L,56);d=len(K)
    z=[[(uq(k,8*a+b))for a,b in product(range(7),range(8))]for k in K]
    if d>15:print(o,j0,k,'large K',d,flush=True);continue
    C0=[]
    for a,b in combinations(range(7),2):
      for s,t in combinations(range(8),2):
        v=[]
        for x,y in combinations_with_replacement(z,2):
           w=prod(x[8*a+s],y[8*b+t])^prod(x[8*a+t],y[8*b+s])
           if x is not y:w^=prod(y[8*a+s],x[8*b+t])^prod(y[8*a+t],x[8*b+s])
           v.append(w)
        C0.append(pk(v))
    rk=len(echel(C0));ker=d*(d+1)//2-rk
    print(o,j0,'Koszul',k,'K',d,'quadratic kernel',ker,'C span',fc,flush=True)
    D0.append(dict(modes=o,j=j0,R=R.tolist(),koszul_rank=k,inverse_dim=d,quad_kernel=ker,Cspan=fc))
    if ker<fc:break
 if D0 and D0[-1]['quad_kernel']<D0[-1]['Cspan']:break
s=json.dumps(dict(coordinate_charts=keep,rows=D0),indent=2)+'\n';Path('scout-D1185-DPS48-saturated-mixed-packet-F4-border.json').write_text(s)
print(sha256(s.encode()).hexdigest())
