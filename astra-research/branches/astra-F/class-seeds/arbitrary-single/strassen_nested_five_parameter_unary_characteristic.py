#!/usr/bin/env python3
"""Physical-isotopy invariant elementary scalars of individual rank-one summands."""
from pathlib import Path
from itertools import combinations, permutations
import json
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_integral_linear_cycles.py')}
exec(compile(Path(S['__file__']).read_text().split('Rows=[];Labels=[];C=[]')[0],S['__file__'],'exec'),S)
M,ctx,zz,den,v2,at0=(S[x] for x in ('M','ctx','zz','den','v2','at0'))
def mm(A,B):return [sum((A[4*j+k]*B[4*k+l] for k in range(4) if A[4*j+k] and B[4*k+l]),zz) for j in range(4) for l in range(4)]
def det(A,C):
 return sum(((-1)**sum(u>v for j,u in enumerate(e) for v in e[j+1:])*prod([A[4*a+b] for a,b in zip(C,e)]) for e in permutations(C)),zz)
def prod(L):
 u=ctx.constant(1)
 for z in L:
  if not z:return zz
  u*=z
 return u
out=[]
for i in range(48):
 K=mm(mm(M[0][i],M[1][i]),M[2][i]);Q=[]
 for d in range(1,5):
  N=sum((det(K,C) for C in combinations(range(4),d)),zz);D=den**d
  if d==1:assert N*den==S['num'](i,i,'single')
  c=at0(N)/at0(D)
  G=N.gcd(D) if N else D
  a,b=N//G,D//G
  row={'power':d,'constant':bool(N==c*D),'value_origin':str(c),'valuation_origin':v2(c) if c else None,'numerator':[[*map(int,k),str(z)] for k,z in a.to_dict().items()],'denominator':[[*map(int,k),str(z)] for k,z in b.to_dict().items()]}
  Q.append(row)
  if N and (N!=c*D or v2(c)<0):print(i,d,'v2o',v2(c),'N',a.factor(),'D',b.factor(),flush=True)
 out.append(Q)
Path(P/'strassen_nested_five_parameter_unary_characteristic_m0.json').write_text(json.dumps(out,indent=1)+'\n')
print('unary eigenvalue invariants nonzero',*(sum(bool(z[d]['numerator']) for z in out) for d in range(4)))
print('unary constants already fractional',[(i,d+1,z['value_origin']) for i,R in enumerate(out) for d,z in enumerate(R) if z['constant'] and z['valuation_origin'] is not None and z['valuation_origin']<0])
