"""Branch-specific exact obstruction/guide for putting the only U contact into a rank-4 packet decomposition."""
from pathlib import Path
from fractions import Fraction
import contextlib,io,json
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_external_lines import span,decompose
from sympy import Matrix, Rational, symbols, factor, Poly,linsolve
from itertools import product
d=Path('../astra-A/FMM-A36-target-first-scheme.json');_,data,_,_,h=read(d);T=[norm(f,w) for w,*f in data]
I=[65,117,147,306];J=287
V=[]
for ax in range(3):
    B,k=span([T[i][1][ax] for i in I])
    G=[T[I[j]][1][ax] for j in k]
    Q=span(G)[0]
    def coord(v,Q=Q,G=G):
        q=decompose(v,Q);assert q is not None
        return [Rational(q.get(i,0)) for i in range(len(G))]
    V.append((G,coord,[coord(T[i][1][ax]) for i in I]))
p=Matrix(V[0][1](T[J][1][0]))
P=Matrix.hstack(*p.T.nullspace()).T
X=[]
for a in range(3):
    A=Matrix.zeros(3,3)
    for it,j in enumerate(I):
        u,v,w=(V[i][2][it] for i in range(3))
        A+=Rational(T[j][0])*u[a]*Matrix(v)*Matrix(w).T
    X.append(A)
Y=[sum((P[i,j]*X[j] for j in range(3)),Matrix.zeros(3,3)) for i in range(2)]
x,y=symbols('x y');det=factor((Y[0]*x+Y[1]*y).det())
pol=Poly(det,x,y)
out=dict(sha=h,packet=I,external=J,line=list(map(str,p)),projection=[[str(v) for v in x] for x in P.tolist()],
    source_slices=[[list(map(str,r)) for r in X0.tolist()]for X0 in X],
    quotient_slices=[[list(map(str,r)) for r in Y0.tolist()]for Y0 in Y],det=str(det),
    factors=[(str(p.as_expr()),k) for p,k in pol.factor_list()[1]])
Path('packet_287_pencil_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out,flush=True)
