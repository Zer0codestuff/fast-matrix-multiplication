#!/usr/bin/env python3
"""Independent bounded search over target-preserving weight chambers, F3."""
from itertools import product,combinations_with_replacement
from collections import defaultdict
from random import Random
import numpy as np
import sys,json,time
p=int(sys.argv[1])if len(sys.argv)>1 else 3
assert p in (2,3,5,7)
rng=Random(10002+p)
dim=(7,8,4)
A=sorted({10*i+j for i in range(1,3)for j in range(1,5)}-{11})
B=[10*i+j for i in range(1,5)for j in range(1,3)]
C=[10*i+j for i in range(1,3)for j in range(1,3)]
ids=(A,B,C)
IDX=list(product(*(range(d)for d in dim)))
targets=[]; slopes=[]
for zz in IDX:
    a,b,c=(ids[i][zz[i]]for i in range(3))
    targets.append(int(a%10==b//10 and a//10==c//10 and b%10==c%10))
    slopes.append([int(a//10==2)-int(c//10==2),int(b%10==2)-int(c%10==2)]
                  +[int(a%10==k)-int(b//10==k)for k in (2,3,4)])
target_all=np.asarray(targets)
SL=np.asarray(slopes)
idx_all=np.asarray(IDX)
old=(0,2,0,3,2)
assert (np.einsum("ij,j->i",SL,old)<=0).sum()==132
cases=int(sys.argv[2])if len(sys.argv)>2 else 25
iters=int(sys.argv[3])if len(sys.argv)>3 else 400
chambers={}
for delta_r,T,s2,s3,s4 in product(range(-4,5),range(0,5),range(-5,6),range(-5,6),range(-5,6)):
    if not s2<=s3<=s4:continue
    V=(delta_r,T,s2,s3,s4)
    w=SL@V<=0;k=tuple(w.tolist())
    if k not in chambers or sum(map(abs,V))<sum(map(abs,chambers[k])):
        chambers[k]=V
for dr,dt,d0,d1,d2 in product((-1,0,1),repeat=5):
    V=tuple(a*11+b for a,b in zip(old,(dr,dt,d0,d1,d2)))
    w=SL@V<=0;k=tuple(w.tolist());chambers.setdefault(k,V)
weights=sorted(chambers.values(),key=lambda z:((SL@z<=0).sum(),sum(map(abs,z)),z))
S0=[old]+weights[:cases//2]+rng.sample(weights[cases//2:],cases-cases//2)
print("field",p,"total chambers",len(chambers),"scout",len(S0),"constraints first stratum",
      [(w,int((SL@w<=0).sum())) for w in S0[:15]],flush=True)
def randvec(k):
    return np.asarray([rng.randrange(p) for _ in range(dim[k])],dtype=np.int16)
seeds=[]
try:
    R=json.load(open("C-FMM-1000-width4-corner-F3-best-state.json"))
    seeds.append((2,[[np.asarray(a,dtype=np.int16)%p for a in q]for q in R["state"]]))
except OSError:pass

def near_diag(ng):
    # Sparse seed with 11 actual terms: choose 11 of the 14 requested monomials.
    s=[]
    for q in rng.sample([k for k,z in enumerate(targets)if z],11):
        u=IDX[q];arr=[np.zeros(dim[k],dtype=np.int16)for k in range(3)]
        for k in range(3):arr[k][u[k]]=1
        s.append(arr)
    return s
def lin(M,b,force,nrand):
    m,n=M.shape
    M=M.copy(); b=b.copy()
    # Strong bias retaining literal target entries and optional random ghost order.
    pri=np.arange(m)+force*(-1000)
    if nrand:
        pri=np.asarray([rng.randrange(100)for _ in range(m)])+force*(-1000)
    order=np.argsort(pri);M=M[order,:];b=b[order]
    r=0;piv=[]
    # Construct pivots row-by-row so no later zero can displace an earlier one.
    tab={}
    for i in range(m):
        d=M[i,:].copy();v=int(b[i])
        while np.any(d):
            j=int(np.flatnonzero(d)[0]);x=int(d[j])
            if j not in tab:
                u=pow(x,-1,p)
                tab[j]=(d*u%p,v*u%p)
                break
            U,z=tab[j]
            d=(d-x*U)%p;v=(v-x*z)%p
    x=np.zeros(n,dtype=np.int16)
    if nrand:
        for j in range(n):
            if j not in tab:x[j]=rng.randrange(p)
    for j in sorted(tab,reverse=True):
        u,v=tab[j]
        x[j]=(v-u[j+1:]@x[j+1:])%p
    return x
global_best=(999,999)
for ci,W in enumerate(S0):
    mask=SL@W<=0
    idx=idx_all[mask]
    Y=target_all[mask]
    YT=Y!=0
    I=idx.T
    groups=[[np.flatnonzero(I[k]==i)for i in range(dim[k])] for k in range(3)]
    def mk_block(S,mode):
        a,b=[k for k in range(3)if k!=mode]
        F=[s[a][I[a]]*s[b][I[b]]%p for s in S]
        for j in range(0,2*h,2):
            F[j]=(S[j+1][a][I[a]]*S[j][b][I[b]]+S[j][a][I[a]]*S[j+1][b][I[b]])%p
            F[j+1]=S[j][a][I[a]]*S[j][b][I[b]]%p
        return np.asarray(F,dtype=np.int16).T
    archive=[]
    for h in (0,2,1):
      locbest=(999,999)
      state0=near_diag(h)
      if h in (1,2):
        state0=(seeds[0][1] if seeds and h==2 else [[randvec(k)for k in range(3)]for _ in range(11)])
      local=[(locbest,state0)]
      for it in range(iters):
        if it==0:S=[[a.copy() for a in s]for s in state0]
        elif it%13==0:S=[[randvec(k)for k in range(3)]for _ in range(11)]
        elif it%17==0 and h==0:S=near_diag(h)
        else:
            q=local[rng.randrange(len(local))][1]
            S=[[a.copy()for a in x]for x in q]
            for z in range(1+it%5):
                jj=rng.randrange(11);a=rng.randrange(3);i=rng.randrange(dim[a])
                S[jj][a][i]=(S[jj][a][i]+rng.randrange(1,p))%p
        seq=rng.sample(range(3),3)
        for jj,mode in enumerate(seq*2):
            M=mk_block(S,mode); X=np.zeros((dim[mode],11),dtype=np.int16)
            for i,R in enumerate(groups[mode]):
                X[i]=lin(M[R,:],Y[R],YT[R],it>0 and (it%3==0 or jj>=3))
            pred=(M*X[I[mode],:]).sum(axis=1)%p
            err=pred!=Y
            fit=(int((err&YT).sum()),int(err.sum()))
            for i,b in enumerate(X.T):S[i][mode]=b.copy()
            if fit<locbest:locbest=fit
            if fit<global_best:
                global_best=fit
                print("best",fit,"weights",W,"h",h,"iteration",it,"constraints",len(Y),flush=True)
                name="C-FMM-1002-width4-corner-F%d-adaptive-best.json"%p
                with open(name,"w")as f:json.dump({"fit":fit,"weights":W,"h":h,"state":[[a.tolist()for a in q]for q in S]},f)
                if fit==(0,0):
                    print("FOUND",name,flush=True)
                    sys.exit(0)
            if fit[0]==locbest[0] and fit[1]<=locbest[1]+3:
                local.append((fit,[[a.copy()for a in q]for q in S]))
                if len(local)>25:local=sorted(local,key=lambda q:q[0])[:12]
      print("scope",ci,W,h,locbest,len(Y),flush=True)
print("NO HIT IN SCOPE, best",global_best)
