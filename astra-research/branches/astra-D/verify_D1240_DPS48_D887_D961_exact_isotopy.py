#!/usr/bin/env python3
"""Try an exact equivalence between D887 boundary and D961 exceptional cores."""
from itertools import product,permutations
from pathlib import Path
from sympy import Matrix,Rational,sqrt,factor,Symbol,solve,zeros,eye
import json,numpy as np
from hashlib import sha256
FILES=[Path('verify-D1232-DPS48-boundary-odd-split-joint.json'),Path('scout-D1239-D961-odd-split-joint.json')]
D=[json.loads(p.read_bytes())for p in FILES]
def K0(t):
 C=[Matrix([[Rational(t)for t in r]for r in p[0]])for p in t['cross_blocks']]
 T=np.array([[[Rational(t)for t in r]for r in p]for p in t['even_target']],object)
 for a,X in enumerate(C):T=np.moveaxis((np.array(X.inv().tolist(),object)@np.moveaxis(T,a,0).reshape(4,16)).reshape(4,4,4),0,a)
 return T.reshape((2,)*6).transpose((2,4,0,5,1,3)).reshape(4,4,4)
Q=np.array([[1,0,0,0],[0,Rational(1,2),Rational(1,2),0],[0,0,0,1],[0,Rational(1,2),Rational(-1,2),0]],object)
def cube(T,a,M):return np.moveaxis((M@np.moveaxis(T,a,0).reshape(4,16)).reshape(4,4,4),0,a)
def quadratics(T):
 for a in range(3):T=cube(T,a,Q)
 S=[{}for _ in range(3)]
 for a in range(3):
    K=np.moveaxis(T,a,0)[3,:3,:3]
    b,c=[i for i in range(3)if i!=a]
    j,k=next((j,k)for j,k in product(range(3),repeat=2)if K[j,k])
    u=K[:,k];v=K[j,:]/K[j,k]
    for m,z in [(b,u),(c,v)]:
      z=z/next(x for x in z if x)
      S[m][a]=Matrix([[z[0],z[1]],[z[1],z[2]]])
 return S
def canonical(Q):
 M,N=[Q[k]for k in sorted(Q)]
 # All rational roots in (x:1), plus infinity if necessary.
 x=Symbol('x');y=solve(M[0,0]*x*x+2*M[0,1]*x+M[1,1],x)
 F=Matrix([[i,1]for i in y]+([[1,0]]if not M[0,0]else []))
 assert F.shape==(2,2)and F.det()
 MM=F*M*F.T;NN=F*N*F.T
 assert MM[0,0]==MM[1,1]==NN[0,1]==0
 v=sqrt(-NN[0,0]/NN[1,1]);assert v.is_Rational
 F=Matrix.diag(1,v)*F
 return F
def rotate(T,H):
 for a,F in enumerate(H):T=cube(T,a,np.kron(np.array(F.tolist(),object),np.array(F.tolist(),object)))
 return T
def encode(T):
 p=next(x for x in T.flat if x);return tuple(x/p for x in T.flat),p
A,B=map(K0,D)
L=[canonical(w)for w in quadratics(A)]
AX=rotate(A,L);target,scale=encode(AX)
G=[Matrix.diag(1,1),Matrix.diag(1,-1),Matrix([[0,1],[1,0]]),Matrix([[0,1],[-1,0]])]
hits=[]
for p in permutations(range(3)):
 BB=np.transpose(B,p)
 M=[canonical(w)for w in quadratics(BB)]
 V=rotate(BB,M)
 for c in product(range(4),repeat=3):
    U=rotate(V,[G[i]for i in c]);rep,s=encode(U)
    if rep!=target:continue
    Z=[x.inv()*G[i]*y for x,i,y in zip(L,c,M)]
    r=s/scale
    assert np.array_equal(rotate(BB,Z),r*A)
    hits.append(dict(perm=p,signs=c,scale=str(r),latent=[[list(map(str,k))for k in z.tolist()]for z in Z]))
print(len(hits),hits[:4],flush=True)
q=Path('verify-D1240-DPS48-D887-D961-even-isotopy.json')
s=json.dumps(dict(inputs={str(p):sha256(p.read_bytes()).hexdigest()for p in FILES},hits=hits),indent=2)+'\n';q.write_text(s);print(sha256(s.encode()).hexdigest())
