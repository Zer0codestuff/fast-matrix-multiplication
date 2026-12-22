#!/usr/bin/env python3
"""Try positive moving-short access by deliberately changing the twelve second-leaf dyads."""
from itertools import product
from pathlib import Path
import argparse,json
from scout_C1241_smirnov_12_local_tangent_access_exact import (
 K,t,val,lim,fr,quo,prim,matrank1,outer,tran,load
)
from scout_C1242_smirnov_12_local_moving_short_tangent import valid,evalnew,smithmap
from fractions import Fraction

INF=999999
def frame(D):
    R=[];P=[];co=[];n=len(D)
    V=[v.copy() for v in D]; W=[[K(int(i==j)) for j in range(n)] for i in range(n)]
    while V:
        zz=[(val(z),i,j) for i,r in enumerate(V) for j,z in enumerate(r) if z]
        if not zz:break
        _,i,j=min(zz);v=V.pop(i);w=W.pop(i)
        u=v[j];v=[x/u for x in v];w=[x/u for x in w]
        for L,X in ((R,co),(V,W)):
            for k,row in enumerate(L):
                x=row[j]
                if x:
                    L[k]=[a-x*b for a,b in zip(row,v)]
                    X[k]=[a-x*b for a,b in zip(X[k],w)]
        R.append(v);P.append(j);co.append(w)
    return (R,P),co
def coords(F,C,v):
    E,P=F;r=v.copy();a=[K.zero]*len(C[0])
    for b,j,c in zip(E,P,C):
        h=r[j]
        if h:
            r=[x-h*y for x,y in zip(r,b)]
            a=[x+h*y for x,y in zip(a,c)]
    return a,r
def residue(x,k):
    return K.zero if val(x)>k else lim(x/t**k)
def may_solve(cols,dst):
    if not cols:return None
    F,C=frame(cols); r0,r=coords(F,C,dst)
    return r0 if not any(r) else None

def calc(W,m,only,helper=False):
    D=load();A=[];C=[]
    for q in D:
        a,_=prim(evalnew(q[1],1,W)); y,_=prim(evalnew(q[2 if not m else 0],2 if not m else 0,W))
        A.append(a if not m else tran(a));C.append(y)
    E=[outer(a,c) for a,c in zip(A,C)];result=[]
    for i,(a,c) in enumerate(zip(A,C)):
        if only and i+1 not in only:continue
        ar=[lim(x) for x in a]
        if not matrank1(ar):continue
        ix=[j for j in range(13) if j!=i]
        L=[E[j] for j in ix];Q,QC=frame(L)
        z,Z=coords(Q,QC,E[i]);v=min(map(val,Z))
        assert v<INF
        W1=[outer(a,[K(int(k==j)) for k in range(8)]) for j in range(8)]
        F,FC=frame(L+W1)
        tmp=tran(ar)
        r=tmp[:2] if any(tmp[:2]) else tmp[2:]
        a2=(list(r)+[K.zero,K.zero]) if not any(tmp[:2]) else ([K.zero,K.zero]+list(r))
        a2=tran(a2)
        V=[quo(F,outer([K(int(k==j)) for k in range(4)],c)) for j in range(4)]
        sm,xx=smithmap(list(map(list,zip(*V))))
        best=next(h for h in sorted(set(sm),reverse=True) if len(fr([list(map(lim,x)) for g,x in zip(sm,xx) if g>=h]+[a2])[1])==sum(g>=h for g in sm))
        if best<v:continue
        X=[x for g,x in zip(sm,xx) if g>=best]
        W2=[list(map(lim,x)) for x in X]
        ca=may_solve(W2,a2);assert ca is not None
        a2=[sum(u*x for u,x in zip(ca,r)) for r in zip(*X)]
        y,U0=coords(F,FC,outer(a2,c))
        if min(map(val,U0))<v:continue
        cdelta=[-x for x in y[len(L):]]
        if helper:
            for j in ix:
                # Add a deliberately high-pole helper along an exactly invisible a_i ⊗ C_j.
                if sum(bool(a[x]*A[j][y]-a[y]*A[j][x]) for x in range(4) for y in range(x+1,4))==0:
                    p0=max(0,-min(map(val,cdelta)))+20
                    cdelta=[x+t**(-p0)*y for x,y in zip(cdelta,C[j])]
        U=[x+y for x,y in zip(outer(a2,c),outer(a,cdelta))]
        u,resU=coords(Q,QC,U);assert resU==U0
        Q0=( [list(map(lim,r)) for r in Q[0]],Q[1] )
        target=[K.zero]*32 + [residue(x,v) for x in resU]
        specs=[];cols=[];hh={}
        for j,hj in enumerate(ix):
            q0=max(-val(z[j]),-val(u[j]));H=v+q0
            s=max(0,max(-val(r[j]) for r in QC))
            if H<=s:continue
            if val(z[j])+H>v and val(u[j])+H>v:continue
            hh[hj]=H
            z0=residue(z[j],v-H);u0=residue(u[j],v-H)
            a0=list(map(lim,A[hj]));c0=list(map(lim,C[hj]))
            for k in range(12):
                if k<4:delta=outer([K(int(i0==k)) for i0 in range(4)],c0)
                else:delta=outer(a0,[K(int(i0==k-4)) for i0 in range(8)])
                q=quo(Q0,delta)
                cols.append([z0*x for x in q]+[u0*x for x in q]);specs.append((hj,k))
        H1=max(v,v-min(map(val,cdelta)))
        A2P=a2.copy();CP=c.copy();AP=a.copy();DP=cdelta.copy()
        Zc=[residue(x,v) for x in Z]
        cols.append(Zc+[K.zero]*32);specs.append(('scale',0))
        for mode,hh0,Nn in [('centerA',H1,4),('centerC',v,8),('secondA',v,4),('deltaC',v,8)]:
            for k in range(Nn):
                vec=[K(int(j==k)) for j in range(Nn)]
                dz=[K.zero]*32;du=[K.zero]*32
                if mode=='centerA':
                    dz=outer(vec,c);du=outer(vec,cdelta)
                if mode=='centerC':
                    dz=outer(a,vec);du=outer(a2,vec)
                if mode=='secondA':
                    du=outer(vec,c)
                if mode=='deltaC':
                    du=outer(a,vec)
                assert all(val(x)>=v-hh0 for x in dz+du)
                # Our equation is local adjustment − target-centre adjustment.
                if mode=='centerA' or mode=='centerC':
                    dz=[-x for x in dz]
                cols.append(quo(Q0,[residue(x,v-hh0) for x in dz])+quo(Q0,[-residue(x,v-hh0) for x in du]))
                specs.append((mode,k))
        cert=may_solve(cols,target)
        if cert is None:
            result.append(dict(term=i+1,v=v,best=best,available=len(cols),solved=False))
            continue
        X=[x.copy() for x in A];Y=[x.copy() for x in C]
        for f,(j,k) in zip(cert,specs):
            if isinstance(j,int):
                if k<4:X[j][k]+=f*t**hh[j]
                else:Y[j][k-4]+=f*t**hh[j]
            if j=='centerA':AP[k]+=f*t**H1
            if j=='centerC':CP[k]+=f*t**v
            if j=='secondA':A2P[k]+=f*t**v
            if j=='deltaC':DP[k]+=f*t**v
        Lp=[outer(X[j],Y[j]) for j in ix]
        Qp=fr(Lp)
        U1=[x+y for x,y in zip(outer(A2P,CP),outer(AP,DP))]
        Wp=[outer(AP,[K(int(k==j)) for k in range(8)]) for j in range(8)]
        sameE0= len(fr([list(map(lim,x)) for x in Qp[0]+Q[0]])[1])==len(Q[0])==len(Qp[0])
        znew=quo(Qp,outer(AP,CP));unew=quo(Qp,U1)
        vznew=min(map(val,znew));vunew=min(map(val,unew))
        sameR=vznew==v and len(fr([[residue(u,v) for u in z] for z in [Z,znew]])[1])==1
        good=sameE0 and sameR and vunew>v
        Qx=fr(Lp+Wp)
        fallback=min(map(val,quo(Qx,U1)))
        obj=dict(term=i+1,v=v,best=best,available=len(cols),solved=True,sameE0=sameE0,newZ=vznew,newU=vunew,fallback=fallback,good=good,
          deformation=[(j+1,k,hh[j],str(c0)) if isinstance(j,int) else (j,k,str(c0)) for (j,k),c0 in zip(specs,cert) if c0],
          tangent_A1=[str(x) for x in AP],tangent_A2=[str(x) for x in A2P],
          tangent_C2=[str(x) for x in CP],tangent_C2prime=[str(x) for x in DP])
        result.append(obj)
        if good:print("GOOD candidate",m,W,obj,flush=True)
    return result

if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--gauge',nargs=5,type=int,default=[0]*5);A.add_argument('--ram',type=int,default=1);A.add_argument('--terms',nargs='*',type=int,default=[]);A.add_argument('--helper',action='store_true');a=A.parse_args()
    *eta,x,y=a.gauge;W=((*eta,0),(x,0),(y,0),a.ram);assert valid(W)>0
    out={}
    for m in (False,True):
        R=calc(W,m,a.terms,a.helper);out[str(m)]=R;print(m,[(r['term'],r['solved'],r.get('good',False),r['available']) for r in R],flush=True)
    Path('C-FMM-1245-SMIRNOV12-COUPLED-REPAIR'+('-HELPER' if a.helper else '')+'.json').write_text(json.dumps(dict(gauge=a.gauge,ram=a.ram,result=out),indent=2)+'\n')
