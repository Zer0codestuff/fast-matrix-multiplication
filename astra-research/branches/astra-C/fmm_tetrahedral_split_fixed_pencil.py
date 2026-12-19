"""Restrict a seven-cube's slice pencil away from the completely free cubic directions."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);a=P.parse_args()
Q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())
V=np.array(base()[1]).reshape(23,3,9)
out={}
h=symbols('h')
for i,U0 in enumerate((3,1,2)):
 q=Q[str(i)]
 S=[Matrix([[sympify(z) for z in row] for row in r]) for r in q['slices']]
 L=Matrix([[sympify(z) for z in row] for row in q['left']])
 D=(L*Matrix(V[11+U0].tolist()).T).row_join(Matrix.eye(7)[:,:2])
 E=D.T.nullspace()
 print('chart',i,'pencil anisotropic dimension',len(E),flush=True)
 O=dict(chart=i,input_basis=[list(map(str,e)) for e in E])
 M=[sum((x*T for x,T in zip(e,S)),Matrix.zeros(7)).applyfunc(expand) for e in E]
 O['directions']=[[[str(v) for v in r] for r in A.tolist()] for A in M]
 O['determinant']=str(factor((M[0]+h*M[1]).det(method='domain-ge')))
 if O['determinant']=='0':
    O['pencil_rank']=(M[0]+h*M[1]).rank()
    O['joint_rank']=Matrix.hstack(*M).rank()
 print(O['determinant'],O.get('pencil_rank'),O.get('joint_rank'),flush=True)
 out[str(i)]=O
 Path(a.out).write_text(json.dumps(out,indent=2))
