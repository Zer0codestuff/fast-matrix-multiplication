"""Exact necessary silent-cube equations in the rank-six/five central strata."""
import argparse,json
from itertools import product,combinations
from pathlib import Path
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly, groebner, solve
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--chart',type=int,default=0)
a=P.parse_args()
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())[str(a.chart)]
S=[Matrix([[sympify(z) for z in row] for row in r]) for r in q['slices']]
B=Matrix([[sympify(z) for z in row] for row in q['B_reg']])
pc=json.loads(Path('C-FMM-165-seven-cube-fixed-pencils.json').read_text())[str(a.chart)]
P0=Matrix([[sympify(z) for z in row] for row in pc['directions'][0]])
E=P0.rref()[1];d=factor(P0.extract(E,E).det())
_,Z=d.as_coeff_mul()
Z=sorted(set(z.base if z.is_Pow else z for z in Z),key=str)
assert len(Z)==2
V=Matrix.hstack(*B[2:,:].nullspace())
K=B*V
S0=[sum((x*M for x,M in zip(v,S)),Matrix.zeros(7)).applyfunc(expand) for v in (V[:,0],V[:,1])]
h=symbols('h')
param=list(map(sympify,q['parameters']))+[h]
out=[]
def gb(E):
    E=[expand(z) for z in E]
    E=[z for z in E if z]
    E=list(dict.fromkeys(E))
    vs=[v for v in param if any(v in w.free_symbols for w in E)]
    r=groebner(E,*vs,order='grevlex')
    return dict(equations=list(map(str,E)),variables=list(map(str,vs)),groebner=[str(f.as_expr()) for f in r.polys])
for z in Z:
 for j,cc in enumerate(((1,h),(0,1))):
    Sx=S0[0]*cc[0]+S0[1]*cc[1]
    # Choose any nonzero constant pivot; if partition A=1 introduces h, some entries remain constant.
    i,k=next((i,k) for i,k in product(range(7),repeat=2) if Sx[i,k].is_number and Sx[i,k]!=0)
    E1=[Sx[i,k]*Sx[u,v]-Sx[i,v]*Sx[u,k] for u,v in product(range(7),repeat=2)]
    E=list(K*Matrix(cc))+E1+[z]
    O=gb(E);O.update(rank_central=6,shear=str(z),kernel_chart=j,pivot=(i,k))
    out.append(O)
    print('six',z,j,'Groebner',O['groebner'],flush=True)
    Path(a.out).write_text(json.dumps(out,indent=2))
 for j in [0]:
    T=Matrix.hstack(*S0)
    RR,CC=next((R,C) for R,C in product(combinations(range(7),2),combinations(range(14),2)) if
               T.extract(R,C).det().is_number and T.extract(R,C).det()!=0)
    L=[T.extract(RR+(i,),CC+(j,)).det() for i,j in product(range(7),range(14)) if i not in RR and j not in CC]
    O=gb(list(K)+L+[z]);O.update(rank_central=5,shear=str(z),pivot=(RR,CC))
    out.append(O)
    print('five',z,'Groebner',O['groebner'],flush=True)
    Path(a.out).write_text(json.dumps(out,indent=2))
