#!/usr/bin/env python3
"""Reduced 32-coordinate system after rational joint splitting of odd modes."""
from pathlib import Path
from fractions import Fraction
from itertools import product
from hashlib import sha256
import json,numpy as np
from scipy.linalg import qr,solve
P=Path('verify-D1232-DPS48-boundary-odd-split-joint.json')
D=json.loads(P.read_text())
T=np.array([[[float(Fraction(t))for t in r]for r in p]for p in D['even_target']])
C=np.array([[[[float(Fraction(t))for t in r]for r in m]for m in x]for x in D['cross_blocks']])
V=np.array([[[float(Fraction(t))for t in r]for r in m]for m in D['odd_embeddings']])
J=json.loads(Path('scout-D1214-DPS48-D887-one-pole-torus-weights.json').read_text())[0]['generator']
K=np.array([[[float(Fraction(t))for t in r]for r in m]for m in J])
L=np.array([[[float(Fraction(t))for t in r]for r in m]for m in json.loads(Path('scout-D1227-DPS48-boundary-involution-blocks.json').read_text())['embeddings']])
Kb=np.array([(np.linalg.inv(l)@x@l)[4:,4:]/2 for l,x in zip(L,K)])
assert np.max(np.abs(Kb@Kb+np.eye(4)))<1e-10
X=np.load('scout-D1228-r16-group0-seed0-cx0.npz')
U=np.array([X[f'arr_{a}'] for a in range(3)])
groups=[[0,3,4,7],[1,2,5,6]]
sols=[]
for trial in (groups,list(reversed(groups))):
 coeff=[]
 for a,g in product(range(3),range(2)):
    P0=np.eye(4)-V[a,:,2*g:2*g+2]@np.linalg.pinv(V[a,:,2*g:2*g+2])
    M=U[a,4:][:,trial[g]]
    coeff+=np.stack([(P0@M).ravel(),(P0@Kb[a]@M).ravel()],axis=1).tolist()
 Q,s,W=np.linalg.svd(np.array(coeff),full_matrices=False)
 sols.append((s[-1],W[-1],trial))
err,(u,v),form=min(sols,key=lambda x:x[0]);assert err<1e-9,(err,sols)
UU=U.copy()
for a in range(3):UU[a,4:]=np.linalg.inv(V[a])@(u*np.eye(4)+v*Kb[a])@U[a,4:]
masks=np.zeros((3,4,8),bool)
for a,g in product(range(3),range(2)):masks[a,2*g:2*g+2,form[g]]=True
assert np.max(np.abs(UU[:,4:][~masks]))<1e-8
X=[];piv=[]
for g in range(2):
 S=np.array([z[4+2*g:6+2*g,form[g]]for z in UU])
 j=np.argmax(np.abs(S),axis=1)
 α=np.array([S[a,j[a],np.arange(4)]for a in range(3)])
 assert np.min(np.abs(α))>1e-7
 piv.append(j.tolist())
 ratios=np.array([S[a,1-j[a],np.arange(4)]/α[a]for a in range(3)])
 weights=1/(4*np.prod(α,axis=0)**2)
 X.append(np.r_[ratios.ravel(),weights])
X=np.asarray(X)
def terms(X,L0=C,P0=piv):
 Q=[]
 for g in range(2):
    K=[np.array([[1,x]if k==0 else [x,1]for x,k in zip(X[g,4*a:4*a+4],P0[g][a])]).T for a in range(3)]
    p=[]
    for a in range(3):
       b,c=[i for i in range(3)if i!=a]
       Z=(K[b][:,None,:]*K[c][None,:,:]).reshape(4,4)
       p.append(L0[a,g]@np.linalg.inv(Z).T)
    Q.append(p)
 return Q
def f(X):
 J=terms(X);R=np.zeros((4,4,4),dtype=X.dtype)
 for g in range(2):R+=np.einsum('ir,jr,kr,r->ijk',*J[g],X[g,12:])
 return R-T
assert np.linalg.norm(f(X))<1e-9
def jac(X):
 h=1e-28
 W=np.zeros((64,32))
 for k in range(32):
    Y=X.astype(np.complex128);Y.flat[k]+=1j*h
    W[:,k]=np.imag(f(Y)).ravel()/h
 return W
Z=jac(X);s=np.linalg.svd(Z,compute_uv=False)
print('split rotation identity',u,v,err,'group',form,'exact target residual',np.linalg.norm(f(X)),flush=True)
print('Jacobian full',sum(s>1.e-9),s[24:],flush=True)
for g in range(2):print(g,'pivots',piv[g],'X',X[g].tolist(),flush=True)
out=Path('scout-D1233-DPS48-boundary-reduced-pair-seed.json')
Y=dict(pivots=piv,seed=X.tolist(),form=form,source=sha256(P.read_bytes()).hexdigest())
z=json.dumps(Y,indent=2)+'\n';out.write_text(z);print(sha256(z.encode()).hexdigest())
