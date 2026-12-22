#!/usr/bin/env python3
"""Identify low-algebra closure or separated blocks in the literal boundary residual."""
from pathlib import Path
from itertools import product
from random import Random
from fractions import Fraction
from hashlib import sha256
import gzip,json
import numpy as np
from verify_D873_DPS48_full_tangent import mod
p=Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz')
D=json.loads(gzip.decompress(p.read_bytes()))
P=251;r=Random(1199)
def cf(X):
 z=np.moveaxis(X,0,0);H=[]
 for a in range(3):
    R=np.moveaxis(z,a,0)
    T,k=mod(R.reshape(len(R),-1).T,P).rref()
    j=[next(i for i in range(len(R))if T[t,i])for t in range(k)]
    z=np.moveaxis(R[j],0,a);H.append(j)
 return z,H
def residue(v): 
 q=Fraction(v);return q.numerator*pow(q.denominator,-1,P)%P
E=np.eye(64,dtype=np.int64).reshape(64,8,8)
G=[]
for q in D:
 X=np.array([[[residue(v)for v in z]for z in y]for y in q['residual']],np.int64)
 U,chart=cf(X)
 assert U.shape==(8,8,8)
 Z=[]
 for a in range(3):
    T=np.moveaxis(U,a,0);H=None
    for _ in range(10):
       w=np.array([r.randrange(P)for _ in range(8)],np.int64)
       L=(w@T.reshape(8,64)%P).reshape(8,8)
       Q=mod(L,P)
       if Q.det():
         Hi=np.array(Q.inv().entries(),np.int64).reshape(8,8)
         H=T@Hi%P;break
    if H is None:Z.append([]);continue
    V=H.reshape(8,64)
    Q=mod(np.concatenate([H@R for R in H],axis=0).reshape(64,64)%P,P).rank()
    C=np.concatenate([(E@R-R@E).reshape(64,64)for R in H],axis=1).T%P
    c=64-mod(C,P).rank()
    Z.append((Q,c))
 print(q['diverging_vertices'],q['u'],Z,flush=True)
 G.append(dict(vertices=q['diverging_vertices'],u=q['u'],coordinate_chart=chart,
      square_product_span_and_commutant_dimensions=Z))
s=json.dumps(G,indent=2)+'\n';Path('scout-D1201-DPS48-boundary-residual-slice-algebra.json').write_text(s)
print(sha256(s.encode()).hexdigest())
