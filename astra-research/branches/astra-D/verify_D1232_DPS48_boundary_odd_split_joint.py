#!/usr/bin/env python3
"""Find rational simultaneous rank-two idempotent splits of all three mixed blocks."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
import numpy as np
from sympy import Matrix,Rational,eye,factor,zeros
D=json.loads(Path('scout-D1227-DPS48-boundary-involution-blocks.json').read_text())
T=np.array([[[Rational(x)for x in r]for r in p]for p in D['target']],object)
L=[]
for a in range(3):
 b,c=[i for i in range(3)if i!=a]
 X=np.transpose(T,[a,b,c])[:4,4:,4:]
 L.append([Matrix(x.tolist())for x in X])
E=[eye(16)[:,j].reshape(4,4)for j in range(16)]
M=[]
for a in range(3):
 b,c=[i for i in range(3)if i!=a]
 Q=[]
 for l,e in product(range(3),E):
    Q.append(Matrix.vstack(*((e*x if l==b else -x*e.T if l==c else zeros(4)).reshape(16,1)for x in L[a])))
 M.append(Matrix.hstack(*Q))
N=Matrix.vstack(*M).nullspace()
print('joint solution space',len(N),flush=True)
B=[[z[16*i:16*(i+1),0].reshape(4,4)for i in range(3)]for z in N]
print('generators spectrum',[factor(p[0].charpoly().as_expr())for p in B],flush=True)
H=[]
for c in sorted(product(range(-5,6),repeat=len(B)),key=lambda z:(sum(abs(i)for i in z),z)):
   if not any(c):continue
   J=[sum((u*v[a]for u,v in zip(c,B)),zeros(4))for a in range(3)]
   eig=sorted(J[0].eigenvals().items(),key=lambda z:z[0].sort_key())
   if len(eig)!=2 or not all(v.is_Rational and e==2 for v,e in eig):continue
   V=[Matrix.hstack(*[(j-v*eye(4)).nullspace()[k]for v,e in eig for k in range(e)]) for j in J]
   if not all(v.det()for v in V):continue
   H.append((c,J,V))
   print('found',c,eig,[v.det()for v in V],flush=True)
   break
assert H
c,J,V=H[0]
C=[x.inv()for x in V]
TT=T.copy()
for a in range(3):
  Emb=eye(8); Emb[4:,4:]=C[a]
  P=np.array(Emb.tolist(),object)
  TT=np.moveaxis((P@np.moveaxis(TT,a,0).reshape(8,64)).reshape(8,8,8),0,a)
II=[]
for a in range(3):
 b,c=[i for i in range(3)if i!=a]
 A=np.transpose(TT,[a,b,c])[:4,4:,4:]
 for ig in [0,1]:
    sl=slice(2*ig,2*(ig+1));so=slice(2-2*ig,4-2*ig)
    assert not any(A[:,sl,so].flat)
 W=[]
 for g in range(2):
    K=Matrix(A[:,2*g:2*g+2,2*g:2*g+2].reshape(4,4).tolist());print(a,g,K.det(),flush=True)
    assert K.det()
    W.append(K)
 II.append([[[str(x)for x in r]for r in K.tolist()]for K in W])
 print('cross relation',a,(W[0].inv()*W[1]).tolist(),flush=True)
Q=Path('verify-D1232-DPS48-boundary-odd-split-joint.json')
S=json.dumps(dict(stabilizer_basis=[[[[str(x)for x in r]for r in j.tolist()]for j in v]for v in B],odd_embeddings=[[[str(x)for x in r]for r in v.tolist()]for v in V],
   adopted_split=c,cross_blocks=II,even_target=[[[str(x)for x in r]for r in p]for p in TT[:4,:4,:4]],all_even_mixed_couplings_checked=True),indent=2)+'\n'
Q.write_text(S);print(sha256(S.encode()).hexdigest())
