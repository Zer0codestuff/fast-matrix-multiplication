"""Exact two-parameter binary discriminant surface for the orbit-three gluing."""
from pathlib import Path
from sympy import symbols,sympify,factor,Poly,resultant
import json
p,h,k,q=symbols('p h k q')
I=json.loads(Path('B-E35-CROSS3-S3-ORBIT-RANK10-pp.json').read_bytes())
A,B,C=map(sympify,I['minors'])
D=factor(B*B-4*A*C)
print('disc',str(D),flush=True)
U=Poly(D.as_numer_denom()[0],k)
print('k-degree',U.degree(),'discriminant in k',factor(U.discriminant()),flush=True)
test=[]
for W in (-p-1,-p-2,-p-3,-p-4,0,1,-1,-2,-3,-4,p,p+1,-2*p,-3*p):
    D0=factor(D.subs(h,W))
    print(W,str(D0),flush=True);test.append((str(W),str(D0)))
O=dict(disc=str(D),degree_k=U.degree(),disc_k=str(factor(U.discriminant())),sections=test,scope='affine 3-centred-orbit chart; binary residual rank2 iff apolar discriminant square and nonzero')
Path('B-E35-CROWN3-S3-DISCRIMINANT-SURFACE.json').write_text(json.dumps(O,indent=2)+'\n')
