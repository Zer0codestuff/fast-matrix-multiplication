#!/usr/bin/env python3
"""Sample the tensor-square witness outside its orientation-preserving scope."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from pathlib import Path
import json
E=[tuple(Q(int(i==j)) for j in range(4)) for i in range(4)]
def cj(a):return a[0],-a[1],-a[2],-a[3]
def mul(a,b):
    w,x,y,z=a; t,r,s,u=b
    return (w*t-x*r-y*s-z*u,w*r+x*t+y*u-z*s,w*s-x*u+y*t+z*r,w*u+x*s-y*r+z*t)
def atlas(a,b,e):
    if not e:return [[a[i]*b[j] for j in range(4)] for i in range(4)]
    pairs=[(mul(a,t),mul(t,b)) for t in E]
    return [[-sum(x[i]*y[j] for x,y in pairs)/2 for j in range(4)] for i in range(4)]
F={(0,0,0):9}
for i in range(1,4):
    F[0,i,i]=1;F[i,0,i]=1;F[i,i,0]=-1
def value(U,V,W):
    return sum(a*b*U[i][x]*V[j][y]*W[k][z] for (i,j,k),a in F.items() for (x,y,z),b in F.items())
Qunit=E+[(Q(1,2),*(Q(x,2) for x in v)) for v in product((-1,1),repeat=3)]
rng=Random(76)
out={}
for e,d in product(range(2),repeat=2):
    minimum=None; hit=None
    for _ in range(6000):
        a,b,c,j=[rng.choice(Qunit) for k in range(4)]
        u,v=(mul(a,c),mul(j,b)) if e==0 else (mul(a,cj(j)),mul(cj(c),b))
        opt=value(atlas(a,b,e),atlas(c,j,d),atlas(u,v,e^d))
        if minimum is None or opt<minimum:
            minimum=opt
            hit=[[str(j) for j in q] for q in (a,b,c,j)]
        if e==d==0:assert opt>=0
    out[str(e)+str(d)]={'minimum':str(minimum),'input_unit_quaternions':hit}
Path('audit-D781-orientation-functional-stress.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
