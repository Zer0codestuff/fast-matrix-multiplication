#!/usr/bin/env python3
"""Compact rational first-variation/Farkas barrier to a global mass=1/64 bound."""
from itertools import product
from pathlib import Path
import json
import numpy as np
import sympy as s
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
def evalQ(a,b,c):
    return [sum(a[x[0],x[1]]*b[x[2],x[3]]*c[x[4],x[5]] for x in p) for p in idx]
def make(a,b,e):
    arr=s.Matrix(4,4,lambda i,j: qmul(qmul(a,tuple(int(k==j) for k in range(4))),b)[i])
    if e:return arr*s.diag(1,-1,-1,-1)
    return arr
alg=[(basis[i],basis[j],tuple(x//2 for x in qmul(basis[i],basis[j]))) for i,j in [(0,0),(3,2),(1,3),(2,1)]]
for v in product((-1,1),repeat=3):
    if v[0]*v[1]*v[2]==1:
        u=(1,*v);alg.append((u,u,tuple(x//2 for x in qmul(u,u))))
rows=[];deriv=[];T=[(mat(a,u),mat(b,r)) for (a,b,c),(r,u,v) in product(alg,repeat=2)]
K=[]
for i in range(4):
 for j in range(i+1,4):
  m=np.zeros((4,4),dtype=np.int64);m[i,j]=1;m[j,i]=-1;K.append(m)
for it,(a,b) in enumerate(T):
    c=(a@b).T; rows.append(eval_(a,b,c))
    if not it:continue
    for k in K:
        ap=a@k;bp=b@k
        deriv.extend([[x+y for x,y in zip(eval_(ap,b,c),eval_(a,b,(ap@b).T))],
                      [x+y for x,y in zip(eval_(a,bp,c),eval_(a,b,(a@bp).T))]])
rr=s.Matrix(rows+deriv);rhs=s.Matrix([256]+[0]*(rr.rows-1))
zz,pp=rr.gauss_jordan_solve(rhs)
base=zz.subs(dict.fromkeys(pp,0));dirs=zz.jacobian(pp)

def ll(a):
 w,x,y,z=a.T
 return np.stack((w,-x,-y,-z,x,w,-z,y,y,z,w,-x,z,-y,x,w),axis=-1).reshape(-1,4,4)
def rr0(a):
 w,x,y,z=a.T
 return np.stack((w,-x,-y,-z,x,w,z,-y,y,-z,w,x,z,y,-x,w),axis=-1).reshape(-1,4,4)
def inv_(a,b,c):
 out=[]
 for p in match:
  q=['?']*6
  for i,(l,r) in enumerate(p):q[l]=q[r]=chr(97+i)
  z=''.join(q)
  out.append(np.einsum(f'n{z[0:2]},n{z[2:4]},n{z[4:6]}->n',a,b,c,optimize=True))
 return np.stack(out,axis=-1)
def param(x):
 q=sum(v*v for v in x)
 return [(1-q)/(1+q),*(2*v/(1+q) for v in x)]
S=[s.Rational(i,2) for i in range(-4,5)] + [s.Rational(i,3) for i in [-2,-1,1,2]]
UP=[param(v) for v in product(S,repeat=3)]
UPf=np.array(UP,dtype=np.float64)
rng=np.random.default_rng(413)
V=[];B=[]
for e,d in [(0,0),(0,1),(1,0),(1,1)]:
    z=rng.integers(0,len(UP),(4,16000))
    a,b,c,j=UPf[z]
    A=ll(a)@rr0(b);BC=ll(c)@rr0(j)
    if e:A*=np.array([1,-1,-1,-1])[None,None,:]
    if d:BC*=np.array([1,-1,-1,-1])[None,None,:]
    V.append(inv_(A,BC,np.swapaxes(A@BC,1,2)))
    B.extend([(tuple(map(int,t)),e,d) for t in z.T])
R=np.concatenate(V)
G=R@np.array(dirs,dtype=np.float64);H=R@np.array(base,dtype=np.float64).ravel()
res=linprog(np.zeros(len(pp)),A_ub=-G,b_ub=H,bounds=[(None,None)]*len(pp),method='highs')
print('sample',len(R),'status',res.message)
assert not res.success
S0=np.vstack((G.T,H));fx=linprog(np.zeros(len(R)),A_eq=S0,b_eq=[0]*len(pp)+[-1],bounds=(0,None),method='highs');assert fx.success
support=[i for i,x in enumerate(fx.x) if x>1e-8]
RR=[]; cert=[]
for i in support:
    (ia,ib,ic,id),oA,oB=B[i];u,v,w,z=[UP[k] for k in (ia,ib,ic,id)]
    A=make(u,v,oA); BC=make(w,z,oB)
    RR.append(evalQ(A,BC,(A*BC).T))
    cert.append({'parity':[oA,oB], 'quaternions':[[str(a) for a in b] for b in (u,v,w,z)]})
RR=s.Matrix(RR);g=RR*dirs;h=RR*base
X=s.Matrix.vstack(g.T,h.T)
y,free=X.gauss_jordan_solve(s.Matrix([0]*len(pp)+[-s.Rational(1,256)]))
assert len(free)==0 and all(v>0 for v in y) and (y.T*g)==s.zeros(1,len(pp)) and (y.T*h)[0]==-s.Rational(1,256)
for i,v in enumerate(y):cert[i]['positive_multiplier']=str(v)
out={'necessary_equalities':len(rows+deriv),'value_rows':len(rows),'first_derivative_rows':len(deriv),
     'rank':rr.rank(),'free_invariant_parameters':len(pp),'sample_count':len(R),'exact_certificate':cert,
     'scale':'normalized F(I,I,I)=1; coefficient solve on doubled quaternion inputs, scaled 256; exact weighted sample evaluation −1'}
Path('audit-D782-small-exact-amplitude-dual-obstruction.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
