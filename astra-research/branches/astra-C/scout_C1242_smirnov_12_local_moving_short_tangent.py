#!/usr/bin/env python3
"""Smith-clock audit of arbitrary moving short tangents modulo the twelve remaining pair dyads."""
from itertools import product
from collections import defaultdict
import argparse,json
from pathlib import Path
from scout_C1241_smirnov_12_local_tangent_access_exact import (
    K,t,val,lim,fr,quo,prim,matrank1,outer,tran,weights,eval_vec,load
)

def smithmap(A):
    a=[v.copy() for v in A];m=len(a);n=len(a[0])
    x=[[K(int(i==j)) for j in range(n)] for i in range(n)]
    s=[]
    for h in range(min(m,n)):
        L=[(val(a[i][j]),i,j) for i in range(h,m) for j in range(h,n) if a[i][j]]
        if not L:break
        d,i,j=min(L);s.append(d)
        a[h],a[i]=a[i],a[h]
        for r in a:r[h],r[j]=r[j],r[h]
        x[h],x[j]=x[j],x[h]
        z=a[h][h]
        for i in range(h+1,m):
            if a[i][h]:
                y=a[i][h]/z;assert val(y)>=0
                a[i]=[u-y*v for u,v in zip(a[i],a[h])]
        for j in range(h+1,n):
            if a[h][j]:
                y=a[h][j]/z;assert val(y)>=0
                for r in a:r[j]-=y*r[h]
                x[j]=[u-y*v for u,v in zip(x[j],x[h])]
    return s+[999999]*(n-len(s)),x

def valid(W):
    E=defaultdict(int)
    for z in load():
        for (i,p,a),(j,q,b),(k,r,c) in product(*z):
            E[i,j,k,p+q+r]+=a*b*c
    residual=[(i,j,k,p) for (i,j,k,p),a in E.items() if p>0 and a]
    return min(p*W[3]+weights(*W[:3],0,i)+weights(*W[:3],1,j)+weights(*W[:3],2,k) for i,j,k,p in residual)

def evalnew(ff,m,W):
    ss=[11,12,21,22] if m==1 else [11,12,21,22,31,32,41,42]
    return [sum((K(c)*t**(W[3]*p+weights(*W[:3],m,j)) for k,p,c in ff if k==j),K.zero) for j in ss]

def calc(W,mirror,col=False):
    D=load();A=[];C=[]
    for q in D:
        a,_=prim(evalnew(q[1],1,W)); y,_=prim(evalnew(q[2 if not mirror else 0],2 if not mirror else 0,W))
        A.append(a if not mirror else tran(a));C.append(y)
    E=[outer(a,c) for a,c in zip(A,C)];out=[]
    for i,(a,c) in enumerate(zip(A,C)):
        ar=[lim(x) for x in a]
        if not matrank1(ar):out.append(dict(term=i+1,rank1_head=False));continue
        L=E[:i]+E[i+1:];Q=fr(L)
        v=min(map(val,quo(Q,E[i])))
        if v==999999:out.append(dict(term=i+1,rank1_head=True,old_residual='zero'));continue
        W1=[outer(a,[K(int(k==j)) for k in range(8)]) for j in range(8)]
        F=fr(L+W1)
        V=[quo(F,outer([K(int(k==j)) for k in range(4)],c)) for j in range(4)]
        sm,x=smithmap(list(map(list,zip(*V))))
        tmp=tran(ar) if col else ar
        r=tmp[:2] if any(tmp[:2]) else tmp[2:]
        a2=(list(r)+[K.zero,K.zero]) if not any(tmp[:2]) else ([K.zero,K.zero]+list(r))
        if col:a2=tran(a2)
        # Intersection rank with span of possible a2 heads modulo a1. Check if a2 in span.
        rank=lambda U:len(fr(U)[1])
        orders=sorted(set(sm),reverse=True)
        best=None
        for d in orders:
            U=[[lim(z) for z in y] for h,y in zip(sm,x) if h>=d]
            RR=rank(U)
            if rank(U+[a2])==RR:best=d;break
        assert best is not None
        out.append(dict(term=i+1,rank1_head=True,old_residual=v,tangent_order=best,margin=best-v,smith=sm))
    return out
if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--gauge',nargs=5,type=int,default=[0]*5);A.add_argument('--ram',type=int,default=1);A.add_argument('--col',action='store_true');a=A.parse_args()
    *eta,x,y=a.gauge;W=((*eta,0),(x,0),(y,0),a.ram);out={}
    m0=valid(W);assert m0>0
    for m in (False,True):
        R=calc(W,m,a.col);out[str(m)]=R;print(m,[(r['term'],r.get('margin','-')) for r in R],flush=True)
    Path('C-FMM-1242-SMIRNOV12-MOVING-SHORT-TANGENT'+('-COL' if a.col else '')+'.json').write_text(json.dumps(dict(gauge=a.gauge,ram=a.ram,error_order=m0,result=out),indent=2)+'\n')
