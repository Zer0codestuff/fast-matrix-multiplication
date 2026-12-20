"""Look for exactly three common rank-one dyads above the rigid two-slice pencil."""
import itertools,json
from pathlib import Path
import sympy as sp
Z=json.load(open('FMM-A1193-rigid-pencil-binary-and-signed-p0.json'))
B=sp.Matrix(Z['matrix_basis']).T
H=sp.Matrix(Z['physical_projection']).applyfunc(sp.Rational)
A=[]
for s,V in Z['exact']:
    D={}
    for v,r in V:
        z=sp.Matrix(v);p=H*z
        j=next(j for j,x in enumerate(p)if x);z=z/p[j]
        assert list(H*z)==s
        D[tuple(z)]=(B*z).reshape(15,11)
    A.append((tuple(s),D))
assert [s for s,_ in A]==[(0,1),(1,0),(1,1)]
U,V,W=[q for _,q in A]
C=[]
def inter(M,N):
    U=sp.Matrix.hstack(*M.columnspace());V=sp.Matrix.hstack(*N.columnspace())
    K=U.row_join(-V).nullspace()
    return [U*z[:U.cols,:]for z in K]
def scalar_solutions(M,N,r,s):
    R=r*s.T
    z=sp.Symbol('k')
    A=M+z*R;B=N+z*R
    f=sp.Integer(0);count=0
    for X in (A,B):
        for I in itertools.combinations(range(15),2):
            for J in itertools.combinations(range(11),2):
                v=sp.expand(X[I,J].det())
                if not v:continue
                f=sp.gcd(f,v);count+=1
                if f==1:return []
    return [(v,R)for v in sp.solve(f,z)if v]
seen=0;pencils=0
for v,u in itertools.product(U,V):
    w=tuple(s+t for s,t in zip(u,v))
    if w not in W:continue
    D0,D1=V[u],-U[v]
    assert D0-D1==W[w]
    pencils+=1
    R=inter(D0,D1);S=inter(D0.T,D1.T)
    print('pencil',pencils,'support',len(R),len(S),flush=True)
    if not R or not S:continue
    if len(R)!=1 or len(S)!=1:
        C.append(dict(easy=False,u=list(map(str,u)),v=list(map(str,v)),axis_dimensions=[len(R),len(S)]))
        continue
    for k,H0 in scalar_solutions(D0,D1,R[0],S[0]):
        K=k*H0
        mats=[D0+K,D1+K,K]
        assert all(M.rank()==1 for M in mats)
        C.append(dict(easy=True,u=list(map(str,u)),v=list(map(str,v)),matrices=[[[str(x)for x in r]for r in M.tolist()]for M in mats]))
with Path('FMM-A1194-rigid-pencil-three-exteriors-pilot.json').open('x')as file:
    json.dump(dict(sample_pencils=pencils,branches=C),file,separators=(',',':'));file.write('\n')
print('sample_pencils',pencils,'branches',len(C),flush=True)
