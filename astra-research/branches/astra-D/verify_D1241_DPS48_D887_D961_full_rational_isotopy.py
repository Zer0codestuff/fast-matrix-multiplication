#!/usr/bin/env python3
"""Replay full rational isotopy and transport the exact 17-product upper."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json,gzip
from sympy import Matrix,Rational,sqrt,eye
import numpy as np
from flint import fmpq as Qs, fmpq_mat as Qm
b0=Path('scout-D1227-DPS48-boundary-involution-blocks.json')
b1=Path('scout-D1239-D961-involution-equiv-target.json')
p0=Path('verify-D1232-DPS48-boundary-odd-split-joint.json')
p1=Path('scout-D1239-D961-odd-split-joint.json')
P=Path('verify-D1240-DPS48-D887-D961-even-isotopy.json')
B=list(map(lambda p:json.loads(p.read_bytes()),[b0,b1]))
C=list(map(lambda p:json.loads(p.read_bytes()),[p0,p1]))
def arr(T):return np.array([[[Rational(t)for t in r]for r in p]for p in T],object)
def cube(T,a,M):return np.moveaxis((np.array(M.tolist(),object)@np.moveaxis(T,a,0).reshape(8,64)).reshape(8,8,8),0,a)
def mat(T):return Matrix([[Rational(t)for t in r]for r in T])
def kron(A,B):
 W=np.kron(np.array(A.tolist(),object),np.array(B.tolist(),object))
 return Matrix(W.tolist())
def blocks(*A):
 M=eye(sum(x.shape[0]for x in A));j=0
 for a in A:
    d=a.shape[0];M[j:j+d,j:j+d]=a;j+=d
 return M
def normals(T,Y):
 c=[[mat(z)for z in m]for m in Y['cross_blocks']]
 R=[[]for _ in range(3)];D=[]
 for a in range(3):
    b,d=[i for i in range(3)if i!=a]
    Z=c[a][0].inv()*c[a][1]
    W=Matrix(np.array(Z.tolist(),object).reshape(2,2,2,2).transpose(0,2,1,3).reshape(4,4).tolist())
    assert W.rank()==1
    i,j=next((i,j)for i,j in product(range(4),repeat=2)if W[i,j])
    R[b].append((a,W[:,j].reshape(2,2)))
    R[d].append((a,W[i,:].reshape(2,2)/W[i,j]))
 vv=[r[0][1]for r in R];factor=[]
 for a in range(3):
    b,d=[i for i in range(3)if i!=a]
    Z=kron(vv[b],vv[d]).inv()*c[a][0].inv()*c[a][1]
    z=Z[0,0];assert Z==z*eye(4)
    factor.append(z)
 scale=[sqrt(factor[a]/(factor[(a+1)%3]*factor[(a+2)%3]))for a in range(3)]
 for a in range(3):
    b,d=[i for i in range(3)if i!=a]
    assert scale[b]*scale[d]*factor[a]==1
 assert all(z.is_Rational for z in scale)
 F=[blocks(c[a][0].inv(),eye(2),scale[a]*vv[a].inv().transpose())*blocks(eye(4),mat(Y['odd_embeddings'][a]).inv()) for a in range(3)]
 for a,M in enumerate(F):T=cube(T,a,M)
 for a in range(3):
    for i,j,k in product(range(4),repeat=3):
       b,c0=[r for r in range(3)if r!=a]
       m=[None]*3;m[a]=i;m[b]=j+4;m[c0]=k+4
       assert T[tuple(m)]==(j//2==k//2 and i==2*(j%2)+k%2)
 return T,F
A,FA=normals(arr(B[0]['target']),C[0]);Q,FB=normals(arr(B[1]['target']),C[1])
r0=next(x for x in json.loads(P.read_bytes())['hits']if x['perm']==[0,1,2])
Z=list(map(mat,r0['latent']));s=Rational(r0['scale']);k=sqrt(1/s);assert k.is_Rational
Z[0]*=k
G=[]
for a in range(3):
 b,c=[i for i in range(3)if i!=a]
 U=Z[a].inv().transpose()
 G.append(blocks(kron(Z[b],Z[c]),U,U))
for a,M in enumerate(G):Q=cube(Q,a,M)
assert np.array_equal(A,Q)
# G maps from B's fully normalized block form to A's normalized block form;
# F reconstructs the original coordinates and is valid over Q.
U=[mat(B[0]['embeddings'][a])*FA[a].inv()*G[a]*FB[a]*mat(B[1]['embeddings'][a]).inv() for a in range(3)]
T=np.array([[[0 for c in range(16)]for b in range(16)]for a in range(16)],object)
f=Path('verify-D961-DPS48-universal-binary-residual.json')
for k,x in json.loads(f.read_bytes())['full_integral_nonzero_residual']:T[k//256,(k//16)%16,k%16]=Rational(x)
T=T[np.ix_(*B[1]['indices'])]
for a,M in enumerate(U):T=cube(T,a,M)
F=Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz')
QQ0=arr(json.loads(gzip.decompress(F.read_bytes()))[0]['residual'])
assert np.array_equal(T,QQ0[np.ix_(*B[0]['indices'])])
Z0=Path('../astra-F/f429-replay/verify_F429_D961_integer17_and_M4_integer49.json')
data=json.loads(Z0.read_bytes())
assert len(data['slots'])==49
old=data['slots'][32:]
print('source slot shape',type(old[0]).__name__,len(old[0]),flush=True)
Term=[]
def embed(R,P):
    X=np.moveaxis(R,P,0).reshape(16,256)
    idx=B[0]['indices'][P];Q0=Matrix(X[idx].tolist());K=Q0.rref()[1];assert len(K)==8
    H=Matrix(X[:,list(K)].tolist())*Q0[:,list(K)].inv()
    assert H*Q0==Matrix(X.tolist())
    return H
E=[embed(QQ0,a)for a in range(3)]
for s0 in old:
    Z=[list(E[a]*U[a]*Matrix([s0[a][j]for j in B[1]['indices'][a]]))for a in range(3)]
    assert all(any(v)for v in Z);Term.append(Z)
Q=np.zeros((16,16,16),object)
for w in Term:
 x,y,z=map(lambda v:np.array(v,object),w)
 Q+=x[:,None,None]*y[None,:,None]*z[None,None,:]
assert np.array_equal(Q,QQ0)
f=Path('verify-D1241-DPS48-D887-D961-full-rational-isotopy-and-r17.json')
s=json.dumps(dict(inputs={str(p):sha256(p.read_bytes()).hexdigest()for p in [b0,b1,p0,p1,P,Z0,F]},success=True,
   source='literal exceptional D961',target='D887 v0=infty u0=0 other vertices (0,0)',exact_compact_coefficients=512,
   exact_ambient_coefficients=4096,full_rational_iso=[[[str(t)for t in r]for r in m.tolist()]for m in U],
   final_17_D887_ambient_factors=[[[str(t)for t in r]for r in m]for m in Term]),indent=2)+'\n'
f.write_text(s);print(sha256(s.encode()).hexdigest())
