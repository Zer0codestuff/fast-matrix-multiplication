"""One-arc quotient obstruction against using fewer than two new WW products."""
from itertools import product
from pathlib import Path
from sympy import Matrix
import json
from certify_E35_opposite_biflag_VWW import lift,mode,sides,Q
V=((1,1,0,0),(0,0,1,1),(1,0,1,0),(0,1,0,1))
pair=[((a,0),((a+1)%3,2))for a in range(3)]+[((a,1),((a+1)%3,3))for a in range(3)]
P=mode(2)[0];D=Matrix.zeros(64,1)
for (a,k,c),z in Q['same_edge_representation']['coefficients']:
 R=[None]*3;R[a],R[(a+1)%3]=sides(P,a,k);R[(a+2)%3]=P[(a+2)%3][c];D+=int(z)*lift(R,(4,4,4))
U=tuple(product(range(4),repeat=3));finds=[]
for x in product((0,1),repeat=6):
    K=[set()for i in range(3)]
    for j,c in zip(x,pair,strict=True):
        a,b=c[j];K[a].add(b)
    B=[Matrix.vstack(*[M.T for M in Matrix([V[i]for i in R]).nullspace()])if R else Matrix.eye(4)for R in K]
    if min(M.rows for M in B)==0:continue
    M={}
    for i,j,k in product(*(range(V.rows)for V in B)):
        q=sum(D[t]*B[0][i,a]*B[1][j,b]*B[2][k,c]for t,(a,b,c) in enumerate(U))
        if q:M[i,j,k]=q
    A=[]
    for a in range(3):
        q,r=(a+1)%3,(a+2)%3
        W=Matrix(B[a].rows,B[q].rows*B[r].rows,lambda i,j:M.get(tuple(i if z==a else j//B[r].rows if z==q else j%B[r].rows for z in range(3)),0))
        A.append(W.rank())
    if max(A)>1:finds.append(dict(cover=x,removed=[sorted(R)for R in K],flattening_rank=A,projected_nonzero=len(M)))
J=dict(sink_quotient_witnesses=finds,exact_two_needed=bool(finds),scope='same-edge-only remainder outside six fixed pure sinks in the WW repeated-edge packet; not an unrestricted cross-arc rank lower bound')
Path('B-E35-BIFLAG-WW-EDGE-RANK-LOWER.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='sink_quotient_witnesses'else v[:4]for k,v in J.items()},flush=True)
