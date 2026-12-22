#!/usr/bin/env python3
"""Convert the same witness to genuinely rational ordinary Frobenius coordinates."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import gzip,json,hashlib
import numpy as np
from math import lcm
doc=json.loads(Path('verify-D809-rank343-exact-Frobenius-descent.json').read_text())
raw0=gzip.open(doc['file'],'rb').read()
assert hashlib.sha256(raw0).hexdigest()==doc['uncompressed_sha256']
terms=[[[Q(v) for v in m] for m in r] for r in json.loads(raw0)]
def mat(A,B):return tuple(sum(A[8*i+k]*B[8*k+j] for k in range(8)) for i,j in product(range(8),repeat=2))
def power(A):return tuple(A[2*(i>>2)+(j>>2)]*A[2*(i>>1&1)+(j>>1&1)]*A[2*(i&1)+(j&1)] for i,j in product(range(8),repeat=2))
G=power([Q(1),Q(1,2),Q(0),Q(13,15)])
Gi=power([Q(1),-Q(15,26),Q(0),Q(15,13)])
assert mat(G,Gi)==tuple(Q(i==j) for i,j in product(range(8),repeat=2))
T=[tuple(mat(mat(G,f),Gi) for f in x) for x in terms]
P=sum(np.prod([sum(v*v for v in f) for f in r]) for r in T)
assert P<Q(8000000,729)
out='8x8x8_m343_Q_D809-plain-Frobenius-factors.json.gz'
rb=(json.dumps([[[str(v) for v in x] for x in r] for r in T],separators=(',',':'))+'\n').encode()
with open(out,'wb') as o:
 with gzip.GzipFile(filename='',fileobj=o,mode='wb',mtime=0) as g:g.write(rb)
rec=dict(P=str(P),upper_rounded=float(P),strict_against_balanced_real_reference='8000000/729',
         exact_by_physical_cyclic_conjugation=True,file=out,sha256_raw=hashlib.sha256(rb).hexdigest())
Path('verify-D809-ordinary-rational-Frobenius-control.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(rec))
