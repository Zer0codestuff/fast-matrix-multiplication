#!/usr/bin/env python3
"""Numerical provisional chart for boundary rank17; exact replay required later."""
from pathlib import Path
from fractions import Fraction
import numpy as np
import gzip,json
from hashlib import sha256
x=np.load('scout-D1225-case0-r17-seed9-complex.npz')
q=Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz')
j=Path('scout-D1201-DPS48-boundary-residual-slice-algebra.json')
Z=json.loads(gzip.decompress(q.read_bytes()))[0]['residual']
I=json.loads(j.read_text())[0]['coordinate_chart']
T=np.array([[[float(Fraction(t))for t in row]for row in mat]for mat in Z],float)[np.ix_(*I)];T0=T.copy()
Q=[]
for a in range(3):
 M=np.moveaxis(T,a,0).reshape(8,64)
 W,s,_=np.linalg.svd(M,full_matrices=False)
 F=np.diag(np.maximum(s,1e-14)**(-1/3))@W.T;Q.append(np.linalg.inv(F))
 T=np.moveaxis((F@M).reshape(8,8,8),0,a)
n=np.linalg.norm(T);T/=n
assert np.max(np.abs(T-x['arr_0']))<1e-12
U=[F@x[f'arr_{a+1}']for a,F in enumerate(Q)]
U[0]*=n
assert np.max(np.abs(np.einsum('ir,jr,kr->ijk',*U)-T0))<1e-11
from random import Random
r=Random(1)
for k in range(U[0].shape[1]):
 z=[x[:,k]for x in U]
 P=[np.argmax(np.abs(v))for v in z];amp=np.prod([v[i]for v,i in zip(z,P)])
 print(k,P,complex(round(amp.real,9),round(amp.imag,9)))
 for a in range(3):
    W=U[a][:,k]/U[a][P[a],k]
    print(' ',a, ' '.join((str(complex(round(v.real,8),round(v.imag,8)))for v in W)))
def arr(a):return [[[float(q.real),float(q.imag)]for q in row]for row in a.T]
s=json.dumps(dict(indices=I,approximate_factors=list(map(arr,U)),source=sha256(q.read_bytes()).hexdigest()),indent=2)+'\n';p=Path('scout-D1226-DPS48-boundary-r17-unwhitened.json');p.write_text(s);print(sha256(s.encode()).hexdigest())
