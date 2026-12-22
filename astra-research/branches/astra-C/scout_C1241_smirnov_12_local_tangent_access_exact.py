#!/usr/bin/env python3
"""Exact Q(t) saturated quotient test for genuine tandem 11+12+2 bridge construction."""
from pathlib import Path
from itertools import product
import argparse,json
from sympy.polys.fields import field
from sympy.polys.domains import QQ
from scout_C1223_width8_paired_smirnov_polar_centers import load

K,t=field('t',QQ)
INF=999999
def val(f):
    if not f:return INF
    return min(k[0] for k in f.numer)-min(k[0] for k in f.denom)
def unit(f):return f/t**val(f) if f else f
def lim(f):
    h=val(f)
    if h>0:return K.zero
    assert h==0
    return K(f.numer[(f.numer.monoms()[-1])]/f.denom[(f.denom.monoms()[-1])])
def fr(D):
    R=[];P=[]
    V=[v.copy() for v in D]
    n=len(V[0])
    while V:
        zz=[(val(z),i,j) for i,r in enumerate(V) for j,z in enumerate(r) if z]
        if not zz:break
        _,i,j=min(zz);v=V.pop(i)
        u=v[j];v=[x/u for x in v]
        for L in (R,V):
            for k,row in enumerate(L):
                x=row[j]
                if x:L[k]=[a-x*b for a,b in zip(row,v)]
        R.append(v);P.append(j)
    assert all(val(x)>=0 for r in R for x in r)
    return R,P
def quo(F,v):
    E,P=F;r=v.copy()
    for b,j in zip(E,P):
        h=r[j]
        if h:r=[a-h*x for a,x in zip(r,b)]
    return r
def prim(x):
    d=min(map(val,x))
    return ([v/t**d for v in x],d) if d<INF else (x,INF)
def matrank1(x):
    return not any(x) or x[0]*x[3]==x[1]*x[2]
def outer(a,b):return [x*y for x in a for y in b]
def tran(a):return [a[0],a[2],a[1],a[3]]
def weights(eta,kappa,lam,f,j):
    i,k=divmod(j,10)
    if f==0:return eta[i-1]+kappa[k-1]
    if f==1:return -kappa[i-1]+lam[k-1]
    return -eta[i-1]-lam[k-1]
def eval_vec(ff, m, W):
    ss=[11,12,21,22] if m==1 else [11,12,21,22,31,32,41,42]
    return [sum((K(c)*t**(p+weights(*W,m,j)) for k,p,c in ff if k==j),K.zero) for j in ss]
def calc(W,mirror,col=False):
    D=load();A=[];C=[];B=[]
    for z in D:
        a,_=prim(eval_vec(z[1],1,W)); y,_=prim(eval_vec(z[2 if not mirror else 0],2 if not mirror else 0,W))
        a=a if not mirror else tran(a)
        A.append(a);C.append(y)
    E=[outer(a,c) for a,c in zip(A,C)];out=[]
    for i,(a,c) in enumerate(zip(A,C)):
        ar=[lim(x) for x in a]
        if not matrank1(ar):out.append(dict(term=i+1,rank1_head=False));continue
        L=E[:i]+E[i+1:];Q=fr(L)
        v=min(map(val,quo(Q,E[i])))
        if v==INF:out.append(dict(term=i+1,rank1_head=True,old_residual='zero'));continue
        W1=[outer(a,[K(int(k==j)) for k in range(8)]) for j in range(8)]
        F=fr(L+W1)
        # In this orientation choose one of the two opposite one-dimensional rulings:
        # shift the row containing a nonzero component into the other output row.
        tmp=tran(ar) if col else ar
        r=tmp[:2] if any(tmp[:2]) else tmp[2:]
        a2=(list(r)+[K.zero,K.zero]) if not any(tmp[:2]) else ([K.zero,K.zero]+list(r))
        if col:a2=tran(a2)
        d=min(map(val,quo(F,outer(a2,c))))
        out.append(dict(term=i+1,rank1_head=True,old_residual=v,tangent_order=d,margin=d-v))
    return out
if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--gauge',nargs=5,type=int,default=[0]*5);A.add_argument('--col',action='store_true');a=A.parse_args()
    *eta,x,y=a.gauge;W=((*eta,0),(x,0),(y,0));out={}
    for m in (False,True):
        R=calc(W,m,a.col);out[str(m)]=R;print(m,R,flush=True)
    Path('C-FMM-1241-SMIRNOV12-MOVING-TANGENT-ACCESS'+('-COL' if a.col else '')+'.json').write_text(json.dumps(dict(gauge=a.gauge,result=out),indent=2)+'\n')
