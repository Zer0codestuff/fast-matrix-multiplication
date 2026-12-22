#!/usr/bin/env python3
from pathlib import Path
import gzip,json
from fractions import Fraction
from itertools import product
from hashlib import sha256
import numpy as np
from verify_D873_DPS48_full_tangent import mod
p=Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz')
q=Path('scout-D1201-DPS48-boundary-residual-slice-algebra.json')
D=json.loads(gzip.decompress(p.read_bytes()))
C=json.loads(q.read_text())
P0=251
watch=[]
for d,c in zip(D,C):
    def red(v):
        x=Fraction(v);return x.numerator*pow(x.denominator,-1,P0)%P0
    T=np.array([[[red(q0)for q0 in r]for r in p0]for p0 in d['residual']],np.int64)[np.ix_(*c['coordinate_chart'])]
    A=np.zeros((512,192),np.int64)
    Z=np.zeros((8,8,8),np.int64)
    for a,i,j in product(range(3),range(8),range(8)):
       Y=np.moveaxis(Z.copy(),a,0);Y[i]=np.moveaxis(T,a,0)[j]
       A[:,64*a+8*i+j]=np.moveaxis(Y,0,a).reshape(512)
    F=mod(A,P0);r=F.rank();J,K=F.nullspace()
    V=np.array(J.entries(),np.int64).reshape(192,192)[:,:K].T.reshape(-1,3,8,8)
    legs=[mod(V[:,a].reshape(K,64),P0).rank()for a in range(3)]
    forms=[]
    for a in range(3):
       # Search transpose pairing A_i H = ± H^T A_i^T by elementary exact linear algebra.
       W=np.moveaxis(T,a,0)
       AA=[]
       for i,j in product(range(8),repeat=2):
          X=(W@np.eye(64,dtype=np.int64)[8*i+j].reshape(8,8))
          AA.append((X-X.transpose(0,2,1)).reshape(512))
       Q=mod(np.stack(AA,axis=1),P0).rank()
       forms.append(64-Q)
    print(d['diverging_vertices'],d['u'],'Lie',192-r,legs,'symmetric',forms,flush=True)
    watch.append(dict(diverging=d['diverging_vertices'],u=d['u'],lie_nullity=192-r,projection_dims=legs,symmetric_mode_pairings=forms))
out=Path('scout-D1211-DPS48-D887-boundary-stabilizer.json');s=json.dumps(watch,indent=2)+'\n';out.write_text(s);print(sha256(s.encode()).hexdigest())
