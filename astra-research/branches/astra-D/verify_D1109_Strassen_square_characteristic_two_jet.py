#!/usr/bin/env python3
"""Verify integral one-digit trace normals used by the squared two-jet result."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
import numpy as np
from sympy import Matrix
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
X,J=standard();X=X.reshape(7,3,2,2)
w=[];R=[]
for i in range(7):
    G=np.zeros((7,3,2,2),np.int64)
    RR=[]
    for a in range(3):
        A,B,C=(X[i,(a+b)%3]for b in range(3));P=A@B@C
        assert np.array_equal(P@P,P) and np.array_equal(P@A,A)
        assert np.array_equal(B@C@P,B@C)
        assert np.array_equal(C@(P@A),C@A)
        G[i,a]=(B@C).T
        RR.append(int(np.trace(P)))
    Y,params=Matrix(J.tolist()).gauss_jordan_solve(Matrix(G.ravel().tolist()))
    Y=Y.subs(dict.fromkeys(params,0))
    assert all(v.q==1 for v in Y if v)
    v=np.array(list(map(int,Y)),np.int64)
    assert np.array_equal(J@v,G.ravel())
    w.append(v.tolist());R.append(RR)

# Check the evaluation of all seven covectors on isolated one-vertex
# infinitesimal complete-atom variations (including central directions).
V=np.stack(w)
for h,a,i in product(range(7),range(3),range(4)):
    E=np.eye(4,dtype=np.int64)[i].reshape(2,2)
    D=np.zeros((7,3,2,2),np.int64)
    D[h,a]=E@X[h,a]
    D[h,(a-1)%3]=-X[h,(a-1)%3]@E
    assert not np.any(V@J.T@D.ravel())
out=dict(normal_integer_covectors=w,max_abs_max=int(np.abs(V).max()),
         cyclic_projector_trace=R,one_digit_normal_equations=7*84,
         individual_vertex_generators=7*3*4,isolated_tangent_evaluations=7*7*3*4)
s=json.dumps(out,separators=(',',':'))+'\n'
Path('verify-D1109-Strassen-square-characteristic-two-jet.json').write_text(s)
print(sha256(s.encode()).hexdigest(),out['max_abs_max'])
