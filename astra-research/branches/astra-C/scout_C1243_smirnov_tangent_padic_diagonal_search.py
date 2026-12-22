#!/usr/bin/env python3
"""Fast p-adic evaluated scout (not a proof) for the asymmetric two-bridge sufficient test."""
from itertools import product
from collections import defaultdict, Counter
import argparse,json
from pathlib import Path
import numpy as np
from scout_C1223_width8_paired_smirnov_polar_centers import load,full

def w(W,m,j):
    i,k=divmod(j,10);u,v,l=W
    if m==0:return u[i-1]+v[k-1]
    if m==1:return -v[i-1]+l[k-1]
    return -u[i-1]-l[k-1]
def trans(v):return [v[0],v[2],v[1],v[3]]
def calc(g,ram,p,prec,m,take,col=False):
    T=load();*u,k,l=g;W=((*u,0),(k,0),(l,0));mod=p**prec;INF=prec+1
    def val(x):
        if not x:return INF
        v=0
        while x%p==0:x//=p;v+=1
        return v
    def row(tt,n):
        U=defaultdict(int)
        for j,k,c in tt:U[j,ram*k+w(W,n,j)]+=c
        ex=min(k for (j,k),v in U.items() if v)
        Z=defaultdict(int)
        for (j,h),v in U.items():Z[j]+=v*pow(p,h-ex,mod)
        ss=[11,12,21,22] if n==1 else [11,12,21,22,31,32,41,42]
        a=[Z[j]%mod for j in ss];u=min(map(val,a))
        return [v//(p**u) for v in a]
    minprec=[prec]
    def fr(D):
        D=[r.copy() for r in D];P=[]
        for _ in range(len(D)):
            h0=INF;x0=None;j0=None
            for i,r in enumerate(D):
                for j,v in enumerate(r):
                    if v and val(v)<h0:h0=val(v);x0=i;j0=j
                    if h0==0:break
                if h0==0:break
            if x0 is None:break
            u=D.pop(x0);rmod=mod//(p**h0);minprec[0]-=h0
            pp=p**h0;y=pow(u[j0]//pp,-1,rmod)
            u=[(x//pp*y)%rmod for x in u];P.append((j0,u))
            for i,r in enumerate(D):
                y=r[j0]
                if y:D[i]=[(a-y*b)%rmod for a,b in zip(r,u)]
        return P
    def quo(F,v):
        for j,b in F:
            u=v[j]
            if u:v=[(a-u*c)%mod for a,c in zip(v,b)]
        return v
    def outer(a,b):return [x*y%mod for x in a for y in b]
    AA=[];CC=[]
    for q in T:
        f=row(q[1],1);AA.append(f if not m else trans(f));CC.append(row(q[0 if m else 2],0 if m else 2))
    E=[outer(a,c) for a,c in zip(AA,CC)];out=[]
    nset=set(take)
    for i,(a,c) in enumerate(zip(AA,CC)):
        if nset and i+1 not in nset:continue
        ar=[y%p for y in a]
        if (ar[0]*ar[3]-ar[1]*ar[2])%p:continue
        L=E[:i]+E[i+1:];minprec[0]=prec;Q=fr(L)
        v=min(map(val,quo(Q,E[i])))
        if v>=minprec[0] or len(Q)<11:continue
        W1=[outer(a,[int(k==j) for k in range(8)]) for j in range(8)]
        tmp=trans(ar) if col else ar
        r=tmp[:2] if any(tmp[:2]) else tmp[2:]
        a2=(list(r)+[0,0]) if not any(tmp[:2]) else ([0,0]+list(r))
        if col:a2=trans(a2)
        minprec[0]=prec;F=fr(L+W1);d=min(map(val,quo(F,outer(a2,c))))
        if d>=minprec[0]:continue
        out.append((i+1,d-v,v,d))
    return out

if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--radius',type=int,default=2);A.add_argument('--ram',type=int,default=1);A.add_argument('--prime',type=int,default=101);A.add_argument('--cap',type=int,default=10000);A.add_argument('--col',action='store_true');a=A.parse_args()
    X,G=full(a.radius);N=X.shape[-1]
    E=defaultdict(int)
    for z in load():
        for (i,p,x),(j,q,y),(k,r,c) in product(*z):E[i,j,k,p+q+r]+=x*y*c
    U=np.minimum.reduce([np.broadcast_to(G['A'][i]+G['B'][j]+G['C'][k]+a.ram*p,(N,)) for (i,j,k,p),v in E.items() if p>0 and v])
    grids=[X[:,i].tolist() for i in np.flatnonzero(U>0)]
    grids.sort(key=lambda g:(sum(map(abs,g)),g))
    out=[];best=-999;bestG=[]
    for n,g in enumerate(grids[:a.cap]):
        for m in (False,True):
            R=calc(g,a.ram,a.prime,45,m,(([7,9,10,13] if m else [6,8,11,12]) if a.col else ([3,4,8] if m else [2,5,10])) if n>100 else [],a.col)
            for i,margin,v,d in R:
                if margin>best:best=margin;bestG=[];print("best",n,g,m,i,margin,v,d,flush=True)
                if margin==best:bestG.append([g,m,i,margin,v,d])
                if margin>0:out.append([g,m,i,margin,v,d])
        if n%100==99: print("scanned",n+1,"/",len(grids),flush=True)
    Path('C-FMM-1243-SMIRNOV12-MOVING-TANGENT-PADIC-SCOUT'+('-COL' if a.col else '')+'.json').write_text(json.dumps(dict(ram=a.ram,valid=len(grids),checked=min(len(grids),a.cap),max_margin=best,witnesses=out,best=bestG[:100]),indent=2)+'\n')
