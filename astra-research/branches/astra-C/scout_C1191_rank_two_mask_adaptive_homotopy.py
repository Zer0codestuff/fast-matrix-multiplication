#!/usr/bin/env python3
"""Numerical only: near-corner-to-rank-two mask continuation, normalized real CP chart."""
from itertools import product
import argparse,json,time
from pathlib import Path
import numpy as np
from scout_C1189_rank_two_single_mask_tangent_lift import oriented_leaf, make, kern, solve


def ph(X):return np.einsum('ir,jr,kr->ijk',*X,optimize=False)
def jac(X):
 A,B,C=X;a,b,c=[len(q) for q in X]
 return np.concatenate([np.einsum('ip,jr,kr->ijkpr',np.eye(a),B,C,optimize=False).reshape(a*b*c,-1),
 np.einsum('ir,jp,kr->ijkpr',A,np.eye(b),C,optimize=False).reshape(a*b*c,-1),
 np.einsum('ir,jr,kp->ijkpr',A,B,np.eye(c),optimize=False).reshape(a*b*c,-1)],axis=1)
def norm(W):
 n=np.vstack([np.linalg.norm(X,axis=0) for X in W]);n=np.maximum(n,1e-120);g=np.exp(np.log(n).mean(axis=0));return tuple(a*(g/b) for a,b in zip(W,n))
def move(X,u):
 Y=[];j=0
 for a in X:Y.append(a+u[j:j+a.size].reshape(a.shape));j+=a.size
 return norm(Y)
def fit(X,T,n):
 r=(ph(X)-T).reshape(-1);e=np.linalg.norm(r);J=jac(X);K=J@J.T;Id=np.eye(len(r));lam=max(1e-12,e*.004);o=0
 for k in range(n):
    z=-(J.T@np.linalg.solve(K+lam*Id,r));Y=move(X,z);s=(ph(Y)-T).reshape(-1); f=np.linalg.norm(s)
    if f<e and max(abs(y).max() for y in Y)<1e4:
        X=Y;r=s;e=f;o+=1;lam=max(1e-15,lam*.69)
        if e<1e-10:break
        J=jac(X);K=J@J.T
    else:lam*=3.2
 return X,float(e),o

def school(t):
 ix=[[(10*i+j) for i in range(1,t+1) for j in (1,2) if i+j!=2],[11,12,21,22],[(10*i+j) for i in range(1,t+1) for j in (1,2)]]
 maps=[{v:i for i,v in enumerate(zz)} for zz in ix];T=np.zeros(tuple(map(len,ix)));D=np.zeros_like(T)
 for i,k,j in product(range(1,t+1),(1,2),(1,2)):
    if (i,k)==(1,1):D[maps[0][22],maps[1][10*k+j],maps[2][10*i+j]]-=1
    else:T[maps[0][10*i+k],maps[1][10*k+j],maps[2][10*i+j]]+=1
 return maps,T,D

def tape(X,maps,st,Y=None,b=0):
 W=[np.zeros((len(a),len(X))) for a in maps]
 for r,q in enumerate(X):
    for i,F in enumerate(q):
        for (j,e),x in F.items():W[i][maps[i][j],r]+=float(x)*st**e
        if Y is not None:
            for (j,e),x in Y[r][i].items():W[i][maps[i][j],r]+=b*float(x)*st**e
 return norm(W)

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--width',type=int,default=4);pa.add_argument('--loops',type=int,default=4);a=pa.parse_args()
 t=a.width;X=oriented_leaf(t,0);maps,T,D=school(t);out=[];rg=np.random.default_rng(1191);best=10
 J=None
 if t==4:
    c=kern(make(X,t,2));y=solve(c,{(0,22,11,11):-1,(0,22,12,12):-1});assert y
    J=[[{} for _ in range(3)] for __ in X]
    for (i,k,j,p),v in y.items():J[i][k][j,p]=v
 for j in range(a.loops):
    base=(.14,.28,.47,.074)[j%4];velocity=[.01,.04,.12,.005][j%4];ss=0.; at=tape(X,maps,base,J,0);samples=[]
    for u in range(35):
        nn=min(1.,ss+velocity);Y,e,k=fit(at,T+nn*D,180)
        if e<max(.001,1.3*(samples[-1][2] if samples else 0)):
            at=Y;ss=nn;samples.append([u,nn,e,k]);velocity=min(.18,velocity*1.35)
        else:at=Y;ss=nn;samples.append([u,nn,e,k]);velocity=min(.18,velocity*1.20)
        if ss>=1:break
    Y,e,n=fit(at,T+D,1000);out.append(dict(width=t,trial=j,base=base,residual=e,scale=max(abs(x).max() for x in Y),history=samples));print({k:v for k,v in out[-1].items() if k!='history'},flush=True)
    if e<best: best=e;np.savez(f'C-FMM-1191-WIP-WIDTH{t}-BEST.npz',A=Y[0],B=Y[1],C=Y[2],residual=e)
    Path(f'C-FMM-1191-WIP-WIDTH{t}-RANKTWO-HOMOTOPY.json').write_text(json.dumps(out,indent=2)+'\n')
