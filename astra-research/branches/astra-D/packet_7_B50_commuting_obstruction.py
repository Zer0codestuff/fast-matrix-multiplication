"""Prove no rank-six quotient at B50 via a two-block commuting-dilation obstruction."""
from pathlib import Path
from itertools import product,combinations
import contextlib,io,json
from sympy import Matrix
with contextlib.redirect_stdout(io.StringIO()):
 import packet_7_B50_projection as S
F=[Matrix(5,5,lambda i,j:S.O[i,j,k])for k in range(4)]
A=[0,4];B=[1,2,3]
assert all(all(not X[i,j] and not X[j,i] for i,j in product(A,B)) for X in F)
for c0 in product(range(1,4),repeat=4):
    H=sum((f*r for f,r in zip(F,c0)),Matrix.zeros(5,5))
    if H.det():break
else:raise RuntimeError('No nonsingular normal')
M=[x*H.inv() for x in F]
pairs=list(combinations(range(4),2));J=[M[i]*M[j]-M[j]*M[i] for i,j in pairs]
data=[]
for Ii,Jj in product(product(A,A),product(B,B)):
    P=[x[Ii[0],Ii[1]] for x in J];Q=[x[Jj[0],Jj[1]] for x in J]
    for i,j in combinations(range(len(pairs)),2):
        v=P[i]*Q[j]-P[j]*Q[i]
        if v:data.append(dict(first_block_index=Ii,other_block_index=Jj,pair1=pairs[i],pair2=pairs[j],
            commutator_vectors=[list(map(str,P)),list(map(str,Q))],minor=str(v)))
assert data
o=dict(source_sha=S.h,packet=S.I,removed_B_coordinate=50,projection_dims=S.D,first_block=A,other_block=B,
    normal_coefficients=c0,normal_determinant=str(H.det()),witness=data[0],n_witnesses=len(data))
Path('packet_7_B50_commuting_obstruction_result.json').write_text(json.dumps(o,indent=2)+'\n')
print(o)
