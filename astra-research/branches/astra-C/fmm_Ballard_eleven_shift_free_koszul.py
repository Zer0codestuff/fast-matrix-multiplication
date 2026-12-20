"""Uniform shifted cores: mixed Koszul row/column masks avoid every variable entry."""
from pathlib import Path
from itertools import combinations
from math import comb
import argparse,json,numpy as np
from flint import nmod_mat,fmpz_mat
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--rows',type=int,default=10);P.add_argument('--trials',type=int,default=60);a=P.parse_args();MOD=65521
Z=np.loadtxt('C-FMM-223-Ballard-matroid-seed.txt',dtype='int64');p=Z[:,0];Z=Z[:,1:];A0=[Z,Z[p[p]],Z[p]]
R0=json.load(open('C-FMM-717-Ballard-eleven-union-registry.json'));I=R0['remaining_reps']

def rm(M):return nmod_mat(M.shape[0],M.shape[1],(M.ravel()%MOD).tolist(),MOD)
def rk(M):return rm(M).rank()
def exact(M):return fmpz_mat(M.shape[0],M.shape[1],M.ravel().tolist()).rank()
def axes(M):
 J=[];r0=0
 for j in range(len(M)):
  W=M[J+[j]];r=rk(W)
  if r>r0:J.append(j);r0=r
 return J

def basis(M):
 d=M.shape[1];N=np.vstack([M,np.eye(d,dtype='int64')]);I=axes(N);F=rm(N[I].T);W=F.inv();L=np.array([[W[i,j] for j in range(d)] for i in range(d)],dtype='int64');return L,N[I].T

def wedge(d,p):
 A=list(combinations(range(d),p));B={w:k for k,w in enumerate(combinations(range(d),p+1))};out=[]
 for j,S in enumerate(A):
  for i in range(d):
   if i in S:continue
   out.append((B[tuple(sorted(S+(i,)))],j,i,(-1)**sum(z<i for z in S)))
 return out

def K(T,p):
 d,b,c=T.shape;R=comb(d,p+1);C=comb(d,p);M=np.zeros((R,c,C,b),dtype='int64');
 for i,j,z,h in wedge(d,p):M[i,:,j,:]=h*T[z].T
 return M.reshape(R*c,C*b)

def Et(v):return np.any(v,axis=0)
def test(T,shifts,goal,rng,cap):
 for m in range(3):
  W=np.moveaxis(T,m,0);d,b,c=W.shape
  for p in range(1,d):
   if p>d-2:continue
   mm=comb(d-1,p);rgoal=(goal-1)*mm+1;k0=K(W,p)
   if min(k0.shape)<rgoal:continue
   V=np.full(k0.shape,False);S=[]
   for vv in shifts:
    Q=np.full(k0.shape,False)
    for ax in vv:
     Q|=K(np.moveaxis(ax,m,0),p)!=0
    V|=Q;S.append(Q)
   nrow,ncol=V.shape;F0=~V.any(axis=1);G0=~V.any(axis=0)
   for trial in range(a.trials):
    if trial==0:R=np.ones(nrow,dtype=bool);C=G0.copy()
    elif trial==1:R=F0.copy();C=np.ones(ncol,dtype=bool)
    elif trial<min(18,2+(1<<len(S))):
     R=np.ones(nrow,dtype=bool);C=np.ones(ncol,dtype=bool)
     for j,S0 in enumerate(S):
      if (trial-2)>>j&1:R&=~S0.any(axis=1)
      else:C&=~S0.any(axis=0)
    elif trial%2==0:
     R=F0|(rng.random(nrow)<(0.10+0.12*(trial%5)));C=~V[R].any(axis=0)
    else:
     C=G0|(rng.random(ncol)<(0.10+0.12*(trial%5)));R=~V[:,C].any(axis=1)
    if min(np.count_nonzero(R),np.count_nonzero(C))<rgoal:continue
    A=k0[R][:,C];z=rk(A);cap[0]+=1
    if z>=rgoal:
     assert not V[R][:,C].any();return dict(mode=m,degree=p,rows=np.flatnonzero(R).tolist(),cols=np.flatnonzero(C).tolist(),rank=z,target=rgoal,core_dims=T.shape,trial=trial)
 return None

J=[]
for msk in I[:a.rows]:
 ids=[i for i in range(23) if msk>>i&1];U=[V[ids] for V in A0];exts=[];cap=[0];cert=None;rng=np.random.default_rng(msk)
 for m in range(3):
  V=U[m];rr=exact(V);ext=[i for i in range(11) if exact(np.delete(V,i,axis=0))<rr];exts.append(ext)
  for k in range(min(len(ext),5),0,-1):
   for X in combinations(ext,k):
    X=list(X);Y=[j for j in range(11) if j not in X];order=[(m+j)%3 for j in range(3)];A,B,C=[U[j] for j in order];W0,F0=basis(A[X+Y]);W1,F1=basis(B[X+Y]);W2,F2=basis(C[X+Y]);
    A1=(A@W0.T)%MOD;B1=(B@W1.T)%MOD;C1=(C@W2.T)%MOD
    ca=axes(A1[Y,k:].T);cb=axes(B1.T);cc=axes(C1.T)
    # Discard zero coordinates only: a further coordinate restriction is safe for shifted cores.
    A1=A1[:,[k+i for i in ca]];B1=B1[:,cb];C1=C1[:,cc];
    T=np.einsum('ia,ib,ic->abc',A1[Y],B1[Y],C1[Y])%MOD
    if min(T.shape)==0:continue
    H=[np.einsum('a,b,c->abc',np.eye(len(ca),dtype='int64')[j],B1[i],C1[i])%MOD for i in X for j in range(len(ca))]
    shift=[H[i*len(ca):(i+1)*len(ca)] for i in range(k)]
    cert=test(T,shift,11-k,rng,cap)
    if cert:
     cert.update(axes=order,anchors=[ids[i] for i in X],coordinates=[ca,cb,cc],bases=[F0.tolist(),F1.tolist(),F2.tolist()]);break
   if cert:break
  if cert:break
 J.append(dict(mask=msk,ids=ids,exterior=exts,certificate=cert,rank_tests=cap[0]));Path(a.out).write_text(json.dumps(J,indent=2));print(msk,bool(cert),cap,flush=True)
