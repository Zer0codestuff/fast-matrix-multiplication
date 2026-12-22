#!/usr/bin/env python3
"""Optional 20-square amplitude control; no new construction family."""
from core import *
from witness import emit
from compare import prior
lib=HERE.parents[3]/'.local/ref/FastMatrixMultiplication/schemes/results'
p=lib/'naive_addition_reduced_ZT'/'5x5x5_m93_c843_ZT.json'
x=json.loads(p.read_bytes())
assert x['m']==93 and x['n']==[5]*3 and not x['z2']
F=np.array([x[k]for k in 'uvw'],dtype=np.int64).reshape(3,93,5,5)
A=[F[0],F[1],F[2].transpose(0,2,1)]
assert valid(A,(5,5,5))==15625
I=expanded((5,5,5),A)
p=emit(I,(20,20,20),'certificate-mm20x20x20-rank4464',dict(outer_sha256=SH,inner_source=p.name,inner_source_sha256=sh(p),styles=[0]*3))
o=HERE/'replay-receipt-square-aux.json';o.write_text(json.dumps(p,indent=2)+'\n');print(o,sh(o))
