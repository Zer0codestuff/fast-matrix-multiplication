"""Both shears vanish: recover the hidden two-cube support from commutator span."""
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly, groebner, linsolve
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);a=P.parse_args()
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())['0']
x,y,c19,c9=symbols('s2 s18 c19 c9')
V0={x:0,y:0,symbols('s17'):0,symbols('s5'):0,c19:1}
S=[Matrix([[sympify(z).subs(V0) for z in row] for row in r]) for r in q['slices']]
q2=json.loads(Path('C-FMM-165-seven-cube-fixed-pencils.json').read_text())['0']
M0,M1=[Matrix([[sympify(z).subs(V0) for z in row] for row in r]) for r in q2['directions']]
K=Matrix.hstack(*Matrix.vstack(M0,M1).nullspace())
V=Matrix.hstack(Matrix.eye(7)[:,0],Matrix([0,1/3-c9,0,1,-1,0,0]).applyfunc(lambda q:q.xreplace({sympify('0.333333333333333'):sympify('1/3')})))
V[1,1]=sympify('1/3')-c9
E=Matrix([[int(j==i) for j in range(7)] for i in (2,5,6)] + [[0,0,0,1,1,0,0],[0,1,0,c9-sympify('1/3'),0,0,0]])
assert E*V==Matrix.zeros(5,2)
R=[sum((x*M for x,M in zip(K[:,i],S)),Matrix.zeros(7)).applyfunc(expand) for i in range(2)]
F=[expand(v) for M in R for v in E*M if expand(v)]
B=Matrix([[sympify(z).subs(V0) for z in row] for row in q['B_reg']])
F.append(factor(B.det(method='domain-ge')))
U0=sorted(set().union(*(f.free_symbols for f in F)),key=str)
G=groebner(F,*U0,order='grevlex')
print('linear support conditions; Groebner', [str(f.as_expr()) for f in G.polys],flush=True)
# On the first fixed-pencil kernel vector, only the one trace-active hidden cube survives.
# Its direction is forced into V, and rank-one is necessary.
M=R[0]
Q=[factor(M.extract(I,J).det()) for I in ((0,1),(0,3),(1,3)) for J in ((0,1),(0,3),(1,3))]
X=[g.as_expr() for g in G.polys]+Q
U=sorted(set().union(*(f.free_symbols for f in X)),key=str)
H=groebner(X,*U,order='grevlex')
print('rank one conditions', [str(f.as_expr()) for f in H.polys],flush=True)
out=dict(K=K.tolist(),hidden_support=V.tolist(),equations=list(map(str,F)),support_groebner=[str(f.as_expr()) for f in G.polys],
         rank_one_equations=list(map(str,Q)),full_groebner=[str(f.as_expr()) for f in H.polys])
Path(a.out).write_text(json.dumps(out,indent=2,default=str))
