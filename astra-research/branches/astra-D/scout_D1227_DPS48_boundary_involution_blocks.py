#!/usr/bin/env python3
"""Block form under the exact rational residual involution, plus numerical seed."""
from pathlib import Path
from fractions import Fraction
from itertools import product
from hashlib import sha256
import numpy as np,json,gzip
from sympy import Matrix, Rational
from flint import fmpq as Q,fmpq_mat as M
sources=[Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz'),Path('scout-D1214-DPS48-D887-one-pole-torus-weights.json'),Path('scout-D1226-DPS48-boundary-r17-unwhitened.json')]
D=json.loads(gzip.decompress(sources[0].read_bytes()))
X=json.loads(sources[1].read_text())
N=json.loads(sources[2].read_text())
G=X[0]['generator']
U=[(np.array(x)[:,:,0]+1j*np.array(x)[:,:,1]).T for x in N['approximate_factors']]
L=[];L0=[];H=[]
for x in G:
 W=Matrix([[Rational(t)for t in row]for row in x])
 J=Matrix.eye(8)+W*W/2
 assert J*J==Matrix.eye(8)
 F=Matrix.hstack(*(J-Matrix.eye(8)).nullspace(),*(J+Matrix.eye(8)).nullspace());assert F.det()
 H.append(J);L.append(F);L0.append(F.inv())
I=N['indices']
T=np.array([[[Q(x)for x in r]for r in p]for p in D[0]['residual']],object)[np.ix_(*I)]
for a in range(3):
 M0=np.moveaxis(T,a,0).reshape(8,64)
 W=np.array([[Q(str(x))for x in r]for r in L0[a].tolist()],object)
 T=np.moveaxis((W@M0).reshape(8,8,8),0,a)
 U[a]=np.array(L0[a]).astype(float)@U[a]
assert not any(T[i,j,k] for i,j,k in product(range(8),repeat=3)if (i//4+j//4+k//4)%2)
K=[0,1,2,3,4,5,8,12]
S=np.diag([1]*4+[-1]*4)
trial0=np.einsum('ir,jr,kr->ijk',*(x[:,K]for x in U))
trial1=np.einsum('ir,jr,kr->ijk',*(S@x[:,K]for x in U))
assert np.linalg.norm(np.array(T,dtype=float)-trial0-trial1)<1e-11
for a,b,c in [(0,0,0),(0,1,1),(1,0,1),(1,1,0)]:
 F=T[4*a:4*(a+1),4*b:4*(b+1),4*c:4*(c+1)]
 print(a,b,c,'support',np.count_nonzero(F),'flatten ranks',[M(np.moveaxis(F,i,0).reshape(4,16).tolist()).rank()for i in range(3)])
 for d in F:
    print(' ',d.tolist())
def out(A):return [[(float(x.real),float(x.imag))for x in v]for v in A[:,K].T]
P=Path('scout-D1227-DPS48-boundary-involution-blocks.json')
s=json.dumps(dict(indices=I,target=[[[str(x)for x in r]for r in p]for p in T],embeddings=[[[str(x)for x in r]for r in q.tolist()]for q in L],numerical_reps=[out(x)for x in U],source=sha256(sources[0].read_bytes()).hexdigest()),indent=2)+'\n';P.write_text(s);print(sha256(s.encode()).hexdigest())
