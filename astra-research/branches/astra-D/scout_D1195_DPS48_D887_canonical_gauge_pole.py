#!/usr/bin/env python3
"""Resolve D887's apparent no-pole line in canonical exterior gauge and test atomwise limits."""
from pathlib import Path
from itertools import product
from collections import Counter
from hashlib import sha256
import json
import numpy as np
from sympy import QQ,Symbol,Rational
from sympy.polys.matrices import DomainMatrix
from verify_D948_DPS48_explicit_palette_torus import model
from fractions import Fraction
import sys
t=Symbol('tau');v0=Symbol('w')
K=QQ.frac_field(t,v0)if '--generic'in sys.argv else QQ.frac_field(t)
t0=K.convert(t);w=K.convert(v0)if '--generic'in sys.argv else K.convert(QQ(1,3))
u=t0+w-1;v=w
one=K.one;zero=K.zero
J=Path('verify-D887-DPS48-five-parameter-splice.json')
D=json.loads(J.read_bytes());T=model();R=D['channels_per_slot']
N=[0]
for r in R:N.append(N[-1]+r)
def p(t,x,y):
    return sum((K.convert(QQ.convert(Rational(str(q))))*x**int(i)*y**int(j)for (i,j),q in t.to_dict().items()),K.zero)
def source(a,key):
    V=[zero]*(N[-1]*4)
    for (i,j),L in D['local_vertex_tapes'][a][key]:
       for k,q in L:V[k]+=q*u**i*v**j
    den=sum((q*u**i*v**j for (i,j),q in D['denominators'][a]),zero)*D['local_vertex_tapes'][a]['scale']
    return np.array([q/den for q in V],object).reshape(N[-1],4)
def mat(X):
    return DomainMatrix(X.tolist(),X.shape,K)
def ord0(f):
    if not f:return 10**6
    m=min(i[0]for i in f.numer.monoms())
    n=min(i[0]for i in f.denom.monoms())
    return m-n
def cast(x):return str(K.to_sympy(x))
def lead(f,j):
    if ord0(f)>j:return zero
    x=f/t0**j
    return K.convert(K.to_sympy(x).subs(t,0))
for a in [0,2]:
    b=u-2*v;y=(b+1)/(b-1)
    x=-(b+1)/(u+2*v+1)if a==0 else -(u+2*v+1)/(b+1)
    assert all(ord0(z)==0 for z in [x,1-x,y,1-y])
    L,R0=source(a,'L_channels'),source(a,'R_channels')
    PP=[];QQ0=[]
    for h in range(32):
       X=np.outer(L[h],R0[h]);tr=sum(np.diag(X),zero)
       assert tr;PP.append(X/tr)
       f,g,d=T[a][-1][h]
       V=[p(z,x,y)for z in f];W=[p(z,x,y)for z in g]
       Y=np.outer(V,W)/p(d,x,y)
       assert sum(np.diag(Y),zero)==one
       QQ0.append(Y)
    E=np.array([[K.convert(i==j)for i in range(16)]for j in range(16)],object).reshape(16,4,4)
    C=[]
    for h,(P,Q)in enumerate(zip(PP,QQ0)):
        C.extend(np.stack([(U@P-Q@U).reshape(-1)for U in E],axis=1).tolist())
        Z=DomainMatrix(C,(len(C),16),K).nullspace()
        if Z.shape[0]==1:break
    assert Z.shape==(1,16)
    H=np.array(Z.to_list()[0],object).reshape(4,4)
    k=min(ord0(q)for q in H.flat)
    H=H/t0**k
    assert all(np.array_equal(H@P,Q@H)for P,Q in zip(PP,QQ0))
    Hi=np.array(mat(H).inv().to_list(),object)
    La=(H@L.T).T; Ra=R0@Hi
    Q=[]
    for h,r in enumerate(R):
      X=La[N[h]:N[h+1]].T;Y=Ra[N[h]:N[h+1]]
      l=min(ord0(x)for x in X.flat);r0=min(ord0(y)for y in Y.flat)
      X0=np.array([[lead(x,l)for x in row]for row in X],object)
      Y0=np.array([[lead(y,r0)for y in row]for row in Y],object)
      ld=mat(X0).rank();rd=mat(Y0).rank()
      Q.append((h,r,l,r0,l+r0,ld,rd))
    print('vertex',a,'rank1',Counter(x[4]for x in Q[:32]),'rank2',Counter(x[4]for x in Q[32:]),flush=True)
    print(Q[32:],flush=True)
    fn=Path(f'scout-D1195-DPS48-D887-vertex-{a}-canonical-pole.json')
    s=json.dumps(dict(vertex=a,path='u=tau+w-1,v=w',generic='--generic'in sys.argv,scores=Q),indent=2)+'\n';fn.write_text(s)
    print(sha256(s.encode()).hexdigest(),flush=True)
