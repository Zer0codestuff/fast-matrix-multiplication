#!/usr/bin/env python3
"""Exact commutants of the three +-- cross-block pencils."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
import numpy as np
from sympy import Matrix,Rational,eye,factor
D=json.loads(Path('scout-D1227-DPS48-boundary-involution-blocks.json').read_text())
T=np.array([[[Rational(x)for x in r]for r in p]for p in D['target']],object)
out=[]
for a in range(3):
 b,c=[i for i in range(3)if i!=a]
 X=np.transpose(T,[a,b,c])[:4,4:,4:]
 L=[Matrix(x.tolist())for x in X]
 A=next(sum((v*q for v,q in zip(p,L)),Matrix.zeros(4))for p in product(range(3),repeat=4)
   if sum((v*q for v,q in zip(p,L)),Matrix.zeros(4)).det())
 W=[v*A.inv()for v in L]
 E=[eye(16)[:,j].reshape(4,4)for j in range(16)]
 Z=Matrix.hstack(*(Matrix.vstack(*((e*x-x*e).reshape(16,1)for x in W))for e in E))
 B=[v.reshape(4,4) for v in Z.nullspace()]
 print("comm",a,len(B),flush=True);assert len(B)>=2
 J=next(v-v.trace()*eye(4)/4 for v in B if v!=v[0,0]*eye(4))
 gamma=J.charpoly().as_expr()
 print(a,b,c,'commutant',factor(gamma),J.eigenvals(),flush=True)
 V=[Matrix.hstack(*((J-x*eye(4)).nullspace())) for x in J.eigenvals()]
 H=[Matrix.hstack(*((J.T-x*eye(4)).nullspace())) for x in J.eigenvals()]
 # Right coefficient-vector spaces are the inverse-dual counterparts of the
 # domain eigenspaces; recover directly from pencil transpose rather than using H.
 Q=[v.T*A.T.inv()for v in L]
 Zr=Matrix.hstack(*(Matrix.vstack(*((e*x-x*e).reshape(16,1)for x in Q))for e in E))
 Cmr=[v.reshape(4,4)for v in Zr.nullspace()]
 print("commr",a,len(Cmr),flush=True);assert len(Cmr)>=2
 Jr=next(v-v.trace()*eye(4)/4 for v in Cmr if v!=v[0,0]*eye(4))
 Vr=[Matrix.hstack(*((Jr-x*eye(4)).nullspace())) for x in Jr.eigenvals()]
 print(' right',factor(Jr.charpoly().as_expr()),Jr.eigenvals(),flush=True)
 out.append(dict(leg_plus=a,first_minus=b,second_minus=c,contr= [[str(x)for x in r]for r in A.tolist()],
  left_commutant=[[[str(x)for x in r]for r in v.tolist()]for v in B],
  right_commutant=[[[str(x)for x in r]for r in v.tolist()]for v in Cmr],
  left_odd_two_planes=[[[str(x)for x in r]for r in v.tolist()]for v in V],
  right_odd_two_planes=[[[str(x)for x in r]for r in v.tolist()]for v in Vr]))
q=Path('verify-D1231-DPS48-boundary-odd-plane-split.json');s=json.dumps(out,indent=2)+'\n';q.write_text(s);print(sha256(s.encode()).hexdigest())
