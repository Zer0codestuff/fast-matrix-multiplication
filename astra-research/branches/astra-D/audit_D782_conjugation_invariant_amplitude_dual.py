#!/usr/bin/env python3
"""Find/check obstruction for reference-atom weight dual on all O4."""
from itertools import product
from random import Random
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as s
import json
from scipy.optimize import linprog

def qmul(a,b):
    w,x,y,z=a;t,r,s,u=b
    return (w*t-x*r-y*s-z*u,w*r+x*t+y*u-z*s,w*s-x*u+y*t+z*r,w*u+x*s-y*r+z*t)
def E(i):return tuple(2*int(i==j) for j in range(4))
basis=[E(i) for i in range(4)]
def mat(a,b,e=0):
    return np.array([qmul(qmul(a,h),b) for h in basis],dtype=np.int64).T//2 * np.array([1,-1,-1,-1] if e else [1]*4)
def pairs(a):
    if not a:yield [];return
    for i in range(1,len(a)):
        for t in pairs(a[1:i]+a[i+1:]):yield [(a[0],a[i])]+t
match=list(pairs(list(range(6))))
idx=[]
for M in match:
    v0=np.empty((64,6),dtype=np.int64)
    for it,z in enumerate(product(range(4),repeat=3)):
        for (i,j),k in zip(M,z):v0[it,i]=v0[it,j]=k
    idx.append(v0)
idx=np.array(idx)
def eval_(A,B,C):
    return list(map(int,(A[idx[:,:,0],idx[:,:,1]]*B[idx[:,:,2],idx[:,:,3]]*C[idx[:,:,4],idx[:,:,5]]).sum(axis=1)))
def eval_pair(A,B):
    return eval_(A,B,(A@B).T)

# Unit quaternions are represented multiplied by 2, matrices by 4 and products by 16.
alg=[(basis[i],basis[j],tuple(x//2 for x in qmul(basis[i],basis[j]))) for i,j in [(0,0),(3,2),(1,3),(2,1)]]
for v in product((-1,1),repeat=3):
    if v[0]*v[1]*v[2]==1:
        u=(1,*v);alg.append((u,u,tuple(x//2 for x in qmul(u,u))))
rows=[eval_pair(mat(a,d),mat(b,c)) for (a,b,_),(c,d,_) in product(alg,repeat=2)]
rs=s.Matrix(rows); rhs=s.Matrix([256]+[0]*63)
z,p=rs.gauss_jordan_solve(rhs)
base=z.subs(dict.fromkeys(p,0)); dirs=s.zeros(len(z),len(p))
for i in range(len(p)):
    dirs[:,i]=z.diff(p[i])
A=np.array([list(base)],dtype=np.float64).ravel()
D=np.array(dirs,dtype=np.float64)
sample=[]
unit=basis+list(product((-1,1),repeat=4))
rng=Random(76)
for parity in [(0,1),(1,0),(1,1),(0,0)]:
    for _ in range(1500):
        a,b,c,d=[rng.choice(unit) for k in range(4)]
        v=eval_pair(mat(a,b,parity[0]),mat(c,d,parity[1]))
        sample.append((v,parity,[a,b,c,d]))
vv=np.array([x[0] for x in sample],dtype=np.float64)
g=vv @ D
h=vv @ A
res=linprog(np.zeros(len(p)),A_ub=-g,b_ub=h,bounds=[(None,None)]*len(p),method='highs')
out={'rank_equalities':rs.rank(),'free_variables':len(p),'finite_sample_feasible':res.success,'sample_count':len(sample),
     'problem':'conjugation-invariant nonnegative functional on all aligned orthogonal atoms; normalized to 1 at identity and 0 at the other 63 slots of the known quaternion formula'}
if not res.success:
    eq=np.vstack((g.T,h))
    f=linprog(np.zeros(len(sample)),A_eq=eq,b_eq=[0]*len(p)+[-1],bounds=(0,None),method='highs')
    assert f.success
    ids=[k for k,x in enumerate(f.x) if x>1e-8]
    block=s.Matrix([sample[k][0] for k in ids])
    b=block*base; aa=block*dirs
    X=s.Matrix.vstack(aa.T,b.T)
    r=s.Matrix([0]*len(p)+[-1])
    y,params=X.gauss_jordan_solve(r)
    if params:
        y=y.subs({p0:s.Rational(float(f.x[j])).limit_denominator(10000) for j,p0 in enumerate(params)})
    assert all(v>=0 for v in y) and X*y==r
    out['exact_certificate']=[{'coefficient':str(w),'orientation':sample[k][1],'doubled_unit_quats':sample[k][2]} for w,k in zip(y,ids)]
    # Sanity recomputes the mathematical contradiction from exact matrices, not numeric LP.
    assert (y.T*block*dirs)==s.zeros(1,len(p)) and (y.T*block*base)[0]==-1
else:
    out['approx_free_parameters']=res.x.tolist()
Path('audit-D782-conjugation-invariant-amplitude-dual.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
