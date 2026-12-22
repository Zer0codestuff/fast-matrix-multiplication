#!/usr/bin/env python3
"""Compare the literal D961 exceptional core, not the ordinary D1069 core."""
from pathlib import Path
src=Path('verify_D1101_F424_F425_fixed_core_arithmetic.py').read_text()
exec(src[:src.index('def degree_and_order')].replace('root=Path(__file__).resolve().parent','root=Path.cwd()'))
import numpy as np
from sympy import Matrix,factor,Rational,eye
from flint import fmpz_mat
X=[dict(base['full_integral_nonzero_residual']).get(i,0)for i in range(4096)]
T=np.array(X,np.int64).reshape(16,16,16)[np.ix_(*P)]
L0=np.zeros((8,8,8),np.int64);A=np.zeros((512,192),np.int64)
for a,i,j in product(range(3),range(8),range(8)):
 V=np.moveaxis(L0.copy(),a,0);V[i]=np.moveaxis(T,a,0)[j]
 A[:,64*a+i*8+j]=np.moveaxis(V,0,a).ravel()
B,n=fmpz_mat(A.tolist()).nullspace();assert n==3
H=[]
for k in range(n):
 vec=np.array([int(B[i,k])for i in range(192)],object).reshape(3,8,8)
 Q=[]
 for x in vec:
    M=Matrix(x.tolist());M=M-M.trace()*Matrix.eye(8)/8
    Q.append(M)
 if any(any(x)for x in Q):H=Q;break
assert H
for W in H:assert W**3==-4*W
def mulmode(W,a,T):
 M=np.moveaxis(T,a,0).reshape(8,64)
 return np.moveaxis((np.array(W.tolist(),object)@M).reshape(8,8,8),0,a)
F=[]
T=T.astype(object)
for a,W in enumerate(H):
 J=eye(8)+W*W/2;assert J*J==eye(8)
 F.append(Matrix.hstack(*(J-eye(8)).nullspace(),*(J+eye(8)).nullspace()))
 assert F[-1].det()
 T=mulmode(F[-1].inv(),a,T)
assert not any(T[i,j,k] for i,j,k in product(range(8),repeat=3)if (i//4+j//4+k//4)%2)
OUT=dict(indices=P,target=[[[str(x)for x in r]for r in p]for p in T],embeddings=[[[str(x)for x in r]for r in q.tolist()]for q in F])
p=Path('scout-D1239-D961-involution-equiv-target.json');s=json.dumps(OUT,indent=2)+'\n';p.write_text(s);print(sha256(s.encode()).hexdigest())
