#!/usr/bin/env python3
"""Replay quaternion eight-term amplitude, ordinary side-four tensor square."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def sc(z,a):
    return tuple(z*x for x in a)
def cj(a):
    return a[0],-a[1],-a[2],-a[3]
def qmul(a,b):
    w,x,y,z=a; t,r,s,u=b
    return (w*t-x*r-y*s-z*u,w*r+x*t+y*u-z*s,w*s-x*u+y*t+z*r,w*u+x*s-y*r+z*t)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def e(i):return tuple(Q(int(j==i)) for j in range(4))
basis=[e(i) for i in range(4)]
tab=[(i,j) for i,j in [(0,0),(3,2),(1,3),(2,1)]]
Qalg=[(basis[i],basis[j],qmul(basis[i],basis[j])) for i,j in tab]
for v in product((-1,1),repeat=3):
    if v[0]*v[1]*v[2]==1:
        u=(Q(1,2),*(Q(x,2) for x in v));Qalg.append((u,u,qmul(u,u)))
assert len(Qalg)==8
err=0
for i,j in product(range(4),repeat=2):
    v=[sum(2*a[i]*b[j]*c[k] for a,b,c in Qalg) for k in range(4)]
    assert tuple(v)==qmul(basis[i],basis[j]);err+=4

def mat(a,b):
    return {(i,j):x for j in range(4) for i,x in enumerate(qmul(qmul(a,basis[j]),b)) if x}
def tr(A):return {(j,i):x for (i,j),x in A.items()}
def mm(A,B):
    C=defaultdict(Q)
    for (i,j),x in A.items():
        for (k,l),y in B.items():
            if j==k:C[i,l]+=x*y
    return {p:x for p,x in C.items() if x}
norm={}
for i,j,k,l in product(range(4),repeat=4):
    assert sum(x*mat(basis[k],basis[l]).get(p,0) for p,x in mat(basis[i],basis[j]).items())==4*int((i,j)==(k,l))
C=defaultdict(Q)
Gram={(i,i):Q(1) for i in range(4)}
terms=0
for (a,b,c),(r,s,t) in product(Qalg,repeat=2):
    A=mat(a,s);B=mat(b,r);D=mat(c,t)
    assert mm(A,B)==D
    for M in (A,B,D):assert mm(tr(M),M)==Gram
    for (i,x),(j,y),(k,z) in product(A.items(),B.items(),tr(D).items()):C[i,j,k]+=Q(1,4)*x*y*z
    terms+=1
out={k:v for k,v in C.items() if v}
want={((i,j),(j,k),(k,i)):Q(1) for i,j,k in product(range(4),repeat=3)}
assert out==want and terms==64
res={'quaternion_scalar_coefficients':err,'ordinary_side':4,'products':terms,'sum_operator_amplitude':16,
  'ordinary_scalar_coefficients':4**6,'nonzero_target':len(want),'gram_checks':3*terms,'visited_entries':len(C)}
Path('audit-D781-quaternion-square-conformal.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res))
