"""Linear simultaneous-diagonalization constraints with a fixed slice pencil on chart 0."""
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly
from sympy.polys.matrices import DomainMatrix
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--slice',type=int,default=1)
P.add_argument('--u');P.add_argument('--v')
a=P.parse_args()
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())['0']
x,y=symbols('s2 s18')
A={symbols('s5'):0,symbols('s17'):0}
if a.u is not None:A[x]=sympify(a.u)
if a.v is not None:A[y]=sympify(a.v)
S=[Matrix([[sympify(z).subs(A) for z in row] for row in r]) for r in q['slices']]
q2=json.loads(Path('C-FMM-165-seven-cube-fixed-pencils.json').read_text())['0']
M0,M1=[Matrix([[sympify(z).subs(A) for z in row] for row in r]) for r in q2['directions']]
P0=M0+a.slice*M1
D0=factor(P0.det(method='domain-ge'))
assert D0!=0
N=P0.adjugate(method='domain-ge').applyfunc(expand)
F=[]
for S0 in S:
    J=(M0*N*S0-S0*N*M0).applyfunc(expand)
    F += [J[i,j] for i in range(7) for j in range(i+1,7) if J[i,j]!=0]
F=list(dict.fromkeys(F))
d=[s for s in (x,y) if s not in A]
Vs=sorted(set().union(*(s.free_symbols for s in F))-set(d),key=str)
Q=Matrix([[f.coeff(v) for v in Vs]+[-f.subs(dict.fromkeys(Vs,0))] for f in F])
D=QQ.frac_field(*d) if d else QQ
M=DomainMatrix.from_Matrix(Q).convert_to(D)
_,cols=M.rref()
Mc=M.extract(range(Q.rows),list(cols))
_,rows=Mc.transpose().rref();X=Mc.extract(list(rows),range(len(cols)))
v=X.det();assert v
r=len(cols)-int(Q.cols-1 in cols)
H=dict(slice_parameter=a.slice,specialization={str(k):str(v) for k,v in A.items()},parameters=list(map(str,Vs)),
       polynomial_count=len(F),variables=len(Vs),rank=r,augmented_rank=len(cols),minor=str(factor(D.to_sympy(v))),
       minor_rows=list(rows),minor_columns=list(cols),det_slice=str(D0),equations=list(map(str,F)))
print({k:v for k,v in H.items() if k not in ('equations','minor_rows','minor_columns')},flush=True)
Path(a.out).write_text(json.dumps(H,indent=2))
