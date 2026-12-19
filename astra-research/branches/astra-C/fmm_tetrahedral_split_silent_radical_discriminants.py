"""Test required nonzero discriminants on the center-radical cubic."""
import argparse,json
from pathlib import Path
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly, groebner, reduced, discriminant
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--chart',type=int,default=0)
a=P.parse_args()
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())[str(a.chart)]
S=[Matrix([[sympify(z) for z in row] for row in r]) for r in q['slices']]
B=Matrix([[sympify(z) for z in row] for row in q['B_reg']])
Q=json.loads(Path('C-FMM-166-seven-cube-silent-kernel-chart0.json').read_text())
V=Matrix.hstack(*B[2:,:].nullspace())
h=symbols('h')
def cubic(x):
    y=sum((v*M for v,M in zip(x,S)),Matrix.zeros(7))
    return expand((x.T*y*x)[0])
for j in range(len(Q)):
    r=Q[j]
    G=list(map(sympify,r['groebner']))
    if r['rank_central']==6:
        w=V*(Matrix([1,h]) if r['kernel_chart']==0 else Matrix([0,1]))
        D=cubic(w)
    else:
        z=symbols('z')
        D=discriminant(cubic(V*Matrix([1,z])),z)
    Z=factor(reduced(expand(D),G,*map(sympify,r['variables']),order='grevlex')[1])
    print(r['rank_central'],r['shear'],r.get('kernel_chart'),str(Z)[:500],flush=True)
    r['required_nonzero_radical_invariant']=str(Z)
Path(a.out).write_text(json.dumps(Q,indent=2))
