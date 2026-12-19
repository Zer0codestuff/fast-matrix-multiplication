"""Exact Strassen Pfaffians on the four-single-cube defect slice seen in C132."""
import argparse,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import symbols, expand, factor, groebner, Matrix
from fmm_ballard_c4_involution import base

P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
_,R,_,_=base()
V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
assert np.array_equal(T0,T0.transpose(1,0,2)) and np.array_equal(T0,T0.transpose(0,2,1))
U=V[11:15,1]
X=symbols('a b c d')
T=[Matrix(T0[i].tolist())+sum((x*int(u[i])*Matrix(np.outer(u,u).tolist()) for x,u in zip(X,U)),Matrix.zeros(9)) for i in range(9)]
B=Matrix(np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()].tolist())
assert sum((T[i] for i in (0,4,8)),Matrix.zeros(9))==B
def comm(A,B0):
    K=A*B*B0-B0*B*A
    return K.applyfunc(expand)
F={}
tests=[((2,),(3,6))]
for zx,zy in tests:
    K=comm(sum((T[x] for x in zx),Matrix.zeros(9)),sum((T[y] for y in zy),Matrix.zeros(9)));assert K.T==-K
    for p,q,r,s in combinations(range(9),4):
        f=expand(K[p,q]*K[r,s]-K[p,r]*K[q,s]+K[p,s]*K[q,r])
        if f==0:continue
        f=f/f.as_content_primitive()[0]
        if f.as_ordered_terms()[0].could_extract_minus_sign():f=-f
        if f not in F:F[f]=(zx,zy,p,q,r,s)
I=groebner(list(F),*X,order='grevlex')
data=dict(variables=list(map(str,X)),vectors=U.tolist(),nonzero_pfaffians=len(F),
          pfaffians=[dict(poly=str(factor(f)),witness=ix) for f,ix in F.items()],
          groebner=list(map(str,I.polys)),factored_groebner=[str(factor(p.as_expr())) for p in I.polys],
          nonzero_at_origin=[dict(poly=str(factor(f)),witness=ix,value=str(f.subs(dict(zip(X,[0]*4))))) for f,ix in F.items() if f.subs(dict(zip(X,[0]*4)))!=0])
Path(a.out).write_text(json.dumps(data,indent=2));print({k:data[k] for k in ('nonzero_pfaffians','factored_groebner')});print('at zero',len(data['nonzero_at_origin']))
