"""Recover and audit the physical four-cell coupling in canonical 3x3 coordinates."""
import itertools,json
from pathlib import Path
import sympy as sp
I=(0,1,2,4)
C=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))['results']
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
K=[]
for i in I:
    D=C[i];P=D['pivot_coordinates'];S=sp.Matrix(D['certificate']['similarity']).applyfunc(sp.Rational)
    L=S.inv()*sp.Matrix(D['certificate']['left_normalizer']).applyfunc(sp.Rational)
    A=sp.zeros(9,63)
    B=[sp.zeros(6,6)for _ in range(63)]
    for j in D['slots']:
        u=sp.Matrix([F['u'][j][p]for p in P[0]])
        w=sp.Matrix([[F['w'][j][p]for p in P[2]]])
        Z=L*u*w*S
        for t,x in enumerate(F['v'][j]):
            if x:
                B[t]+=x*Z
    for t,X in enumerate(B):
        Y=X[:3,:3]
        assert X==sp.diag(Y,Y)
        A[:,t]=Y.reshape(9,1)
    assert A.rank()==9
    K.append(A)
A=sp.Matrix.vstack(*K[:3]);J=A.rref()[1]
assert len(J)==27
M=K[3][:,list(J)]*A[:,list(J)].inv()
assert K[3]==M*A
out=[]
for k in range(3):
    H=M[:,9*k:9*(k+1)]
    def resh(t=False):
        return sp.Matrix(9,9,lambda p,q:H[3*(p//3)+(q//3),3*(q%3)+(p%3) if t else 3*(p%3)+(q%3)])
    r=[resh(t).rank()for t in (False,True)]
    W=[]
    for t,z in enumerate(r):
        if z!=1:continue
        J0=resh(bool(t))
        j=next(j for j in range(9)if any(J0[:,j]))
        X=J0[:,j];i=next(i for i,x in enumerate(X)if x)
        Y=J0[i,:]/X[i];P=X.reshape(3,3);Q=Y.reshape(3,3).T
        assert P.det() and Q.det()
        for u,v in itertools.product(range(3),repeat=2):
            B=sp.zeros(3);B[u,v]=1
            assert P*(B.T if t else B)*Q==H[:,3*u+v].reshape(3,3)
        W.append(dict(transpose=bool(t),left=P.tolist(),right=Q.tolist()))
    print(I[k],'map rank',H.rank(),'Kronecker rearrangements',r,'decomp',W,flush=True)
    out.append(dict(cell=I[k],rank=H.rank(),H=H.tolist(),rearrangement_ranks=r,decompositions=W))
with Path('FMM-A891-coupled-quad-cell-algebra.json').open('x')as f:
    json.dump(dict(cells=I,target_cell=I[3],source_pivots=J,maps=out,canonical_slice_maps=[X.tolist()for X in K]),
              f,indent=2,default=str);f.write('\n')
