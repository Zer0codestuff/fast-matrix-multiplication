#!/usr/bin/env python3
from itertools import product
from fractions import Fraction
import json
L=[A for A in product((-1,0,1),repeat=4)
   if any(A)and next(v for v in A if v)==1 and A[0]*A[2]<=0 and A[1]*A[3]<=0]
j=[d for d in map(json.loads,open('edge-pair-dual-exact.jsonl'))if d['sign']==-1][0]
D=j['denominator'];W=j['dual']
y=[1,1,0,0];d=[0,0,1,1]
target=[2*y[a]*y[b]*y[c]+d[a]*y[b]*y[c]+y[a]*d[b]*y[c]+y[a]*y[b]*d[c]+int(a==b==c and a<2)
        for a,b,c in product(range(4),repeat=3)]
assert sum(x*y for x,y in zip(target,W))==6*D
R=[];checked=0
for A,B,C in product(L,repeat=3):
    v=[a*b*c for a,b,c in product(A,B,C)]
    z=sum(a*b for a,b in zip(W,v))
    assert abs(z)<=D;checked+=2
    if abs(z)==D:R.append([(1 if z>0 else -1)*x for x in v])
assert checked==27648 and len(R)==160
print(len(R))
for a in R:print(*a)
print(*target)
