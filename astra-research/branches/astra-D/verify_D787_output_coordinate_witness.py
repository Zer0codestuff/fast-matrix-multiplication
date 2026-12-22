#!/usr/bin/env python3
"""Exact independent rational witnesses for the DPS output-coordinate proxy."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import json

U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
C=[[1,0,0,1],[0,1,0,-1],[0,0,1,1],[1,1,0,0],[-1,0,1,0],[0,0,0,1],[1,0,0,0]]
def M(x): return [x[:2],x[2:]]
def flat(x):return x[0]+x[1]
def mm(x,y):return [[sum(a*b for a,b in zip(u,v)) for v in zip(*y)] for u in x]
def inv(x):
    (a,b),(c,d)=x; D=a*d-b*c; assert D
    return [[F(d,D),F(-b,D)],[F(-c,D),F(a,D)]]
def signrot(k):return [[1,-1],[1,1]] if k else [[1,0],[0,1]]
def g(y,k=0):return mm(signrot(k),[[F(1),F(1,2)],[F(0),y]])
def bounds_sqrt(x,scale):
    assert x>0
    q=isqrt(x.numerator*scale**2//x.denominator)
    assert F(q,scale)**2<=x<F(q+1,scale)**2
    return F(q,scale),F(q+1,scale)
r=[]
for case,ys,goal in [
    ('small',(F(13,15),F(14,17),F(3,4)),F('5.1085')),
    ('sharp',(F(33,38),F(66,79),F(43,57)),F('5.107935')),
]:
    G=[g(y,k=j==2) for j,y in enumerate(ys)]
    H=[inv(a) for a in G]
    zz=[[flat(mm(mm(G[j],M(tv[j])),H[(j+1)%3])) for j in range(3)] for tv in zip(U,V,C)]
    for ij,jk,ki in product(range(4),repeat=3):
        q=sum(a[ij]*b[jk]*c[ki] for a,b,c in zz)
        assert q==int(ij%2==jk//2 and jk%2==ki//2 and ki%2==ij//2)
    rt=[bounds_sqrt(sum(t*t for t in a)*sum(t*t for t in b),10**13) for a,b,c in zz]
    bb=[tuple(sum(abs(c[j])*rt[i][a] for i,(t,b,c) in enumerate(zz)) for a in range(2)) for j in range(4)]
    assert max(y for x,y in bb)<goal
    r.append(dict(case=case,parameters=list(map(str,ys)),exact_G=[list(map(str,flat(t))) for t in G],
                  bound_goal=str(goal),all_four_output_intervals=[[str(x),str(y)] for x,y in bb],
                  all_four_output_values_approx=[[float(x),float(y)] for x,y in bb],
                  first_axis='A row',physical_C_is_output_transpose=True,
                  exact_factors=[list(map(lambda w:list(map(str,w)),t)) for t in zz],
                  brent_equations=64))
# Eq. 36 from DPS: each of the six rank-one products has input weight 4/3;
# special term has weight 2. Compare the four exact sums from |W|, as (a+b sqrt3).
from operator import add
cabs=[[(0,F(1,6)),(F(1,2),0),(F(1,2),0),(0,F(1,2))],
      [(0,F(1,3)),(0,0),(1,0),(0,0)],
      [(0,F(1,3)),(1,0),(0,0),(0,0)],
      [(0,F(1,6)),(F(1,2),0),(F(1,2),0),(0,F(1,6))],
      [(0,F(1,2)),(F(1,2),0),(F(1,2),0),(0,F(1,2))],
      [(0,F(1,6)),(F(1,2),0),(F(1,2),0),(0,F(1,2))],
      [(0,F(2,3)),(0,0),(0,0),(0,0)]]
bd=[tuple(sum(cabs[i][j][k]*(2 if i==4 else F(4,3)) for i in range(7)) for k in range(2)) for j in range(4)]
assert bd==[(0,F(31,9)),(F(13,3),0),(F(13,3),0),(0,F(23,9))]
exact_lower_ref=F(31,9)*bounds_sqrt(F(3),10**13)[0]
assert exact_lower_ref>F('5.9659')
report={'witnesses':r,'DPS_Eq36_comparator_coefficients_a_b_sqrt3':[list(map(str,x)) for x in bd],
        'verified_relative_reduction_vs_DPS_Eq36_over':'14.37%',
        'scope':'Exact upper certificates on same output-coordinate proxy. No global optimum or hardware claim.'}
assert (exact_lower_ref-F('5.107935'))/exact_lower_ref>F('0.1437')
Path('verify-D787-output-coordinate-witness.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps([(a['case'],a['all_four_output_values_approx']) for a in r]))
