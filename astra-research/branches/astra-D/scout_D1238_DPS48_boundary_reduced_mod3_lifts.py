#!/usr/bin/env python3
"""Check exact first Hensel step for finite orbit-pair hits."""
from pathlib import Path
src=Path('scout_D1235_DPS48_boundary_normalized_even_mod3.py').read_text()
exec(src[:src.index('for x in T.flat:')])
from collections import Counter
import gzip
S=[[[1,0],[0,1]]]+[[[1,s],[0,3]]for s in range(3)]+[[[0,1],[3,0]]]
H=json.loads(Path('scout-D1237-DPS48-boundary-mod3-lattice-targets.json').read_text())
V=[(1,0),(1,1),(1,2),(0,1)]
perm=list(product(range(4),repeat=3))
targets=[]
dOut=[]
for y in H:
 I=y['palette'];n=y['common_divisor'];X=T.copy()
 for a in range(3):
    b,c=[i for i in range(3)if i!=a]
    Z=np.kron(np.array(S[I[b]],object),np.array(S[I[c]],object))
    X=np.moveaxis((Z@np.moveaxis(X,a,0).reshape(4,16)).reshape(4,4,4),0,a)
 targets.append([Fraction(str(x))/n for x in X.ravel()])
def invmod(A,m):
 B=np.c_[A.copy(),np.eye(len(A),dtype=np.int64)]
 for j in range(len(A)):
   k=next((i for i in range(j,len(A))if B[i,j]%3),None)
   if k is None:raise ValueError('bad matrix')
   B[[j,k]]=B[[k,j]]
   B[j]=B[j]*pow(int(B[j,j]),-1,m)%m
   for i in range(len(A)):
      if i!=j:B[i]=(B[i]-B[i,j]*B[j])%m
 return B[:,len(A):]
def fmod(x,ctr,inds,m):
  X=np.zeros((4,4,4),np.int64)
  for g in range(2):
    K=[]
    for a in range(3):
       c=np.array([[1,x[16*g+4*a+i]]if v==0 else [x[16*g+4*a+i],1]for i,v in enumerate(inds[g][a])]).T
       K.append(c)
    Q=[]
    for a in range(3):
       b,c=[i for i in range(3)if i!=a]
       Z=(K[b][:,None,:]*K[c][None,:,:]).reshape(4,4)%m
       Q.append(invmod(Z,m).T)
    X=(X+np.einsum('ir,jr,kr,r->ijk',*Q,np.array(x[16*g+12:16*g+16])))%m
  return (X.reshape(-1)-ctr)%m
def rank3(A):
 B=A.copy();n=0
 for j in range(B.shape[1]):
    if n==B.shape[0]:break
    T=np.where(B[n:,j]!=0)[0]
    if not len(T):continue
    k=int(T[0])+n;B[[n,k]]=B[[k,n]]
    B[n]=B[n]*B[n,j]%3
    c=B[:,j].copy();c[n]=0
    B=(B-c[:,None]*B[n])%3;n+=1
 return n,B
Z=Counter()
lines=Path('D1237-mod3-lattice-targets-all.out')
for l in lines.read_text().splitlines():
 i,*k=map(int,l.split());P=[];X=[]
 for g in range(2):
    U=[[V[(k[4*g+a]>>(2*j))&3]for j in range(4)]for a in range(3)]
    p=[[(0 if a else 1)for a,b in u]for u in U];P.append(p)
    X += [u[1-r]for v,w in zip(U,p)for u,r in zip(v,w)]
    X += [1 if not (k[4*g+3]>>j&1)else -1 for j in range(4)]
 t=np.array([v.numerator*pow(v.denominator,-1,9)%9 for v in targets[i]])
 y=fmod(X,t,P,9)
 assert not any(y%3),(i,k)
 J=[]
 for a in range(32):
    XL=X.copy();XL[a]+=3;z=fmod(XL,t,P,9)
    J.append(((z-y)%9)//3)
 M=np.stack(J,axis=1)
 r,_=rank3(M);s,C3=rank3(np.c_[M,-(y//3)%3])
 Z[i,r,s]+=1
 if r==s:dOut.append(dict(key=[i,*k],pivots=P,coords=X,jac_rank=r))
print('hist',dict(Z),'passing',len(dOut))
p=Path('scout-D1238-DPS48-boundary-reduced-mod3-lifts.json');z=json.dumps(dOut,indent=2)+'\n';p.write_text(z);print(sha256(z.encode()).hexdigest())
