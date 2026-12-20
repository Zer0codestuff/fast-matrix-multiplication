#!/usr/bin/env python3
"""Independent exact termwise 2-adic count and Brent check at a defined chart point."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import json
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_integral_linear_cycles.py')}
exec(compile(Path(S['__file__']).read_text().split('Rows=[];Labels=[];C=[]')[0],S['__file__'],'exec'),S)
M=S['M'];v2=S['v2'];d=S['den'](0,0,0,0,1);assert d
F=tuple(tuple(tuple(f(0,0,0,0,1) for f in R) for R in V) for V in M)
# All denominator factors are placed on a single tensor factor for this replay.
F=(tuple(tuple(a/d for a in R) for R in F[0]),F[1],F[2])
local=[[min(v2(x) for x in A) for A in F[q]] for q in range(3)]
v=[sum(local[q][i] for q in range(3)) for i in range(48)]
err=0
for a,b,c in product(range(16),repeat=3):
 lhs=sum(F[0][j][a]*F[1][j][b]*F[2][j][c] for j in range(48))
 rhs=a%4==b//4 and b%4==c//4 and c%4==a//4
 err+=lhs!=rhs
assert not err
N=[i for i,t in enumerate(v) if t<0];print('exact Brent checks 4096, errors',err,'fractional slots',len(N),N,'valuations',v)
Path(P/'strassen_nested_five_parameter_sharp_attainment_m0.json').write_text(json.dumps({'chart_point':[0,0,0,0,1],'fractional_slots':N,'slot_valuations':v,'brent_checks':4096,'brent_errors':err},indent=1)+'\n')
