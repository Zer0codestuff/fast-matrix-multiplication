"""Singular pencil: seven cubes imply a tiny span of compressed commutation defects."""
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, QQ, sympify, Poly
from itertools import combinations,product
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--slice',type=int,default=1)
P.add_argument('--axes',default='x,y,zero')
a=P.parse_args()
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())['0']
x,y=symbols('s2 s18')
scases=dict(x={y:0},y={x:0},zero={x:0,y:0})
out={}
for p in a.axes.split(','):
 A={symbols('s5'):0,symbols('s17'):0}|scases[p]
 S=[Matrix([[sympify(z).subs(A) for z in row] for row in r]) for r in q['slices']]
 q2=json.loads(Path('C-FMM-165-seven-cube-fixed-pencils.json').read_text())['0']
 M0,M1=[Matrix([[sympify(z).subs(A) for z in row] for row in r]) for r in q2['directions']]
 J=Matrix.hstack(M0,M1).T.rref()[1]
 nr=len(J);h=7-nr
 Q0=M0.extract(J,J);Q1=M1.extract(J,J)
 P0=Q0+a.slice*Q1
 D0=factor(P0.det(method='domain-ge'))
 assert D0!=0, (p,J,a.slice)
 N=P0.adjugate(method='domain-ge').applyfunc(expand)
 F=[]
 for S0 in S:
    S0=S0.extract(J,J)
    K=(Q0*N*S0-S0*N*Q0).applyfunc(expand)
    F.append([K[i,j] for i,j in combinations(range(nr),2)])
 FF=Matrix(F)
 z=([x] if p=='x' else [y] if p=='y' else [])
 extra=sorted(set().union(*(w.free_symbols for w in FF))-set(z),key=str)
 # Exact rational constant minors after a quick degree filter:
 witness=[];remaining=[]
 for I,J0 in product(combinations(range(7),h+1),combinations(range(FF.cols),h+1)):
    M=FF.extract(I,J0)
    if any(all(v==0 for v in r) for r in M.tolist()):continue
    tmp=M.subs(dict.fromkeys(extra,0))
    K0=factor(tmp.det(method='domain-ge'))
    if K0==0:continue
    K=factor(M.det(method='domain-ge'))
    if not (K.free_symbols&set(extra)):
        witness.append(dict(rows=I,cols=J0,det=str(K)))
        # A nonzero rational coefficient times a monomial is a uniform obstruction on this stratum.
        if len(Poly(K,*z).terms())==1 if z else bool(K):break
    else:
        if len(remaining)<20:remaining.append(dict(rows=I,cols=J0,det=str(K)))
 O=dict(axis=p,visible_dimension=nr,hidden_count=h,slice_parameter=a.slice,det_slice=str(D0),witnesses=witness,
        remainder_sample=remaining,matrix=[[str(v) for v in r] for r in FF.tolist()])
 out[p]=O
 print(p,'dim',nr,'det',D0,'constant witness',witness[:8],flush=True)
 Path(a.out).write_text(json.dumps(out,indent=2))
