"""Recompute the four-exterior witness from physical slots; it is not a tensor identity."""
import json,itertools
from pathlib import Path
import numpy as np
import flint,sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json')); I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
Z=json.load(open('FMM-A1124-four-exterior-relaxation-base.json'))['witness'];h=Z['helpers'];m=Z['profile'];raw=I+h;ext=4
E=next(z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if z['helpers']==h)
C=next(z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))if z['helpers']==h)
L=sp.Matrix(E['lines']);n=L.rows
U,V,W=[sp.Matrix([F[k][i]for i in raw])for k in 'uvw'];U,V,W=[B[:,list(B.rref()[1])]for B in (U,V,W)]
piv=list(L.T.rref()[1]);B=L[piv,:].inv()
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def rank(X):return flint.fmpz_mat(X.tolist()).rank()
fs=[];data=[];A={int(j):list(map(read,B))for j,B in Z['factors'].items()}
X=[read(v)for v in Z['generic_exterior_middle']]
assert len(X)==ext and all(v.row_join(L[j,:].T).rank()==2 for v in X for j in range(n))
for c in E['cuts']:
    g=dict(zip(c['J'],c['y']));f=B*sp.Matrix([g.get(j,0)for j in piv]);fs.append(f);q=V*f
    M=sum((q[i]*U[i,:].T*W[i,:]for i in range(len(raw))),sp.zeros(U.cols,W.cols))
    data.append(np.array(M.tolist(),dtype=np.int64))
tight=[]
for i,p in enumerate(C['cuts']):
    J=p['J'];support=[j for j in p['sup']if m[j]]
    b=sum(m[j]for j in support)+ext
    assert b>=p['rank']
    for k in (0,1):
        M=np.hstack([data[t] if k==0 else data[t].T for t in J]);r=rank(M);assert r<=b
        if r!=b:continue
        support0=support+[n]
        assert all(any((fs[t].T*v)[0]for t in J)for v in X)
        R=sp.Matrix(M.tolist());Q=sp.Matrix.hstack(*[A[j][k]for j in support0])
        assert Q.rank()==b and R.row_join(Q).rank()==b
        tight.append(dict(index=i,side=k,active=support0,cap=b))
assert tight==Z['panels']
def fake(i,j,k):
    b=sum(A[g][0][i,0]*L[g,j]*A[g][1][k,0]for g in A if g<n)
    return b+sum(A[n][0][i,l]*X[l][j,0]*A[n][1][k,l]for l in range(ext))
def real(i,j,k):
    return sum(U[t,i]*V[t,j]*W[t,k]for t in range(len(raw)))
q=next((x for x in itertools.product(range(U.cols),range(V.cols),range(W.cols))if fake(*x)!=real(*x)))
out=dict(helpers=h,profile=m,verified=True,ordinary_rank_checks=2*len(C['cuts']),projected_rank_caps=len(C['cuts']),
         saturated_panels=len(tight),coordinate_of_difference=list(q),relaxation_value=str(fake(*q)),actual_weight=str(real(*q)))
with Path('FMM-A1127-independent-four-exterior-relaxation.json').open('x')as file:json.dump(out,file,indent=2);file.write(chr(10))
print(out,flush=True)
