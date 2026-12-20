#!/usr/bin/env python3
"""Exact dual certificate for total negative 2-valuation under all diagonal physical gauges."""
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import json
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_integral_linear_cycles.py')}
exec(compile(Path(S['__file__']).read_text().split('Rows=[];Labels=[];C=[]')[0],S['__file__'],'exec'),S)
M=S['M'];v2=S['v2'];d=S['den'](0,0,0,0,1);assert d
F=tuple(tuple(tuple(f(0,0,0,0,1) for f in R) for R in V) for V in M)
F=(tuple(tuple(a/d for a in R) for R in F[0]),F[1],F[2])
ng,nu,nd=12,144,48
q=ng+nu+nd;objective=np.array([0]*(ng+nu)+[1]*nd)
rows=[];b=[];lab=[]
for m in range(3):
 for i in range(48):
  for j,x in enumerate(F[m][i]):
   if not x:continue
   r,c=divmod(j,4)
   rows.append({ng+48*m+i:1,4*m+r:-1,4*((m+1)%3)+c:1})
   b.append(v2(x));lab.append((m,i,j))
for i in range(48):
 rows.append({ng+i:-1,ng+48+i:-1,ng+96+i:-1,ng+nu+i:-1})
 b.append(0);lab.append((-1,i,-1))
A=lil_matrix((len(rows),q))
for i,R in enumerate(rows):
 for j,c in R.items():A[i,j]=c
bound=[(0,0) if j in (0,4,8) else (None,None) if j<ng+nu else (0,None) for j in range(q)]
r=linprog(objective,A_ub=A.tocsr(),b_ub=b,bounds=bound,method='highs')
assert r.success
s=[Fraction(float(x)).limit_denominator(10000) for x in r.ineqlin.marginals]
assert all(x<=0 for x in s)
ct=[Fraction(0)]*q
for u,R in zip(s,rows):
 for j,x in R.items():ct[j]+=u*x
assert all(ct[j]==objective[j] for j in range(ng+nu) if j not in (0,4,8))
assert all(ct[j]<=objective[j] for j in range(ng+nu,q))
V=sum(x*y for x,y in zip(s,b))
g=[round(x) for x in r.x[:ng]]
w=[sum(min(v2(x)+g[4*m+j//4]-g[4*((m+1)%3)+j%4] for j,x in enumerate(F[m][i]) if x) for m in range(3)) for i in range(48)]
D=sum(max(0,-v) for v in w)
print('real diagonal-gauge lower',V,'integer-exponent witness',D,'gauge',g,'nonzero dual support',sum(bool(x) for x in s),'vals',w)
J={'real_lower':str(V),'integral_gauge':g,'actual_deficit':D,'valuations':w,'multipliers':[(L,str(a),c) for L,a,c in zip(lab,s,b) if a]}
Path(P/'strassen_nested_five_parameter_diagonal_deficit_m0.json').write_text(json.dumps(J,indent=1)+'\n')
