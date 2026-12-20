"""Audit exact helper-only lower bounds independently on physical compact tensors."""
import collections,itertools,json
from pathlib import Path
import numpy as np
import flint
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
G=json.load(open('FMM-A933-primitive-helper-packets-and-direct-sums.json'))['results']
out=collections.Counter()
for r in G:
    J=r['helpers']; C=r['certificate'];assert C
    U=[]
    for k in 'uvw':
        A=flint.fmpq_mat([F[k][j]for j in J]);V,d=A.rref()
        Q=[next(j for j in range(A.ncols())if V[i,j])for i in range(d)]
        U.append(np.array([[F[k][i][j]for j in Q]for i in J],dtype=np.int64))
    T=np.einsum('pi,pj,pk->ijk',*U,optimize=True)
    r0=C['method'];x=max(flint.fmpz_mat(np.moveaxis(T,j,0).reshape(T.shape[j],-1).tolist()).rank()for j in range(3))
    if r0=='ordinary flattening':assert x>=5
    else:
        M=np.moveaxis(T,C['axis'],0);d,u,v=M.shape
        if r0=='Koszul':
            A,B,Z=[M[j]for j in C['selected']];C0=np.zeros_like(A)
            X=np.block([[C0,-Z,B],[Z,C0,-A],[-B,A,C0]])
            assert flint.fmpz_mat(X.tolist()).rank()>=9
        elif r0=='noncommuting normalized slices':
            N=sum(int(z)*A for z,A in zip(C['normalizing'],M))
            Q=[sp.Matrix(N).inv()*sp.Matrix(A)for A in M];i,j=C['chosen']
            assert any(Q[i]*Q[j]-Q[j]*Q[i])
        elif r0=='no invertible slice':
            assert (u,v)==(4,4)
            # Determinant has degree at most four separately in each
            # coordinate; exact interpolation grid implies identically zero.
            for x0 in itertools.product(range(5),repeat=d):
                assert flint.fmpz_mat(sum(a*b for a,b in zip(x0,M)).tolist()).det()==0
        else:raise ValueError(r0)
    out[r0]+=1
print(dict(out),flush=True)
with Path('FMM-A943-independent-helper-only-rank-audit.json').open('x')as file:
    json.dump(dict(method_counts=dict(out),n=len(G)),file,indent=2);file.write('\n')
