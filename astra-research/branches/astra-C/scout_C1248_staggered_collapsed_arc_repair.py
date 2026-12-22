#!/usr/bin/env python3
"""Try centre emission and compatible tangent at a new site on a verified collapsed rank-one arc."""
import json
from itertools import product
from pathlib import Path
from scout_C1246_alternative_smirnov13_tangent_access_exact import load
from scout_C1242_smirnov_12_local_moving_short_tangent import evalnew
from scout_C1241_smirnov_12_local_tangent_access_exact import K,t,val,lim,fr,quo,prim,outer,tran
from scout_C1244_smirnov12_curvature_tangent_repair import frame,coords,residue,may_solve
from scout_C1247_alternate_smirnov_collapsed_quadratic_arc import vstr

INF=999999
def Z0():return [K.zero]*32
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(a,h):return [x*h for x in a]
def basis(n,j):return [K(int(k==j)) for k in range(n)]
def calc(LX,LY,a,c,a2,dc,R,v):
    L=[outer(x,y) for x,y in zip(LX,LY)];O,OC=frame(L)
    Z=outer(a,c);U=add(outer(a2,c),outer(a,dc))
    z,zr=coords(O,OC,Z);u,ur=coords(O,OC,U)
    Q0=([list(map(lim,x)) for x in O[0]],O[1])
    target=R+Z0();cols=[];spec=[];hh={}
    Hrep=[]
    # Permit the derivative to be a scalar multiple of the original direction.
    cols.append(Z0()+R);spec.append(('speed',0));Hrep.append(0)
    for j in range(len(L)):
        h0=max(-val(z[j]),-val(u[j]));H=v+h0
        s=max(0,max(-val(r[j]) for r in OC))
        if H<=s:continue
        if val(z[j])+H>v and val(u[j])+H>v:continue
        hh[j]=H
        z0=residue(z[j],v-H);u0=residue(u[j],v-H)
        a0=list(map(lim,LX[j]));c0=list(map(lim,LY[j]))
        for k in range(12):
            q=quo(Q0,outer(basis(4,k),c0) if k<4 else outer(a0,basis(8,k-4)))
            cols.append(scale(q,-z0)+scale(q,-u0));spec.append((j,k));Hrep.append(H)
    H1=max(v,v-min(map(val,dc)));H2=max(v,v-min(map(val,a2)))
    for mode,h,Nn in [('centerA',H1,4),('centerC',H2,8),('secondA',v,4),('deltaC',v,8)]:
        for k in range(Nn):
            b=basis(Nn,k);dz=Z0();du=Z0()
            if mode=='centerA':dz=outer(b,c);du=outer(b,dc)
            if mode=='centerC':dz=outer(a,b);du=outer(a2,b)
            if mode=='secondA':du=outer(b,c)
            if mode=='deltaC':du=outer(a,b)
            cols.append(quo(Q0,[residue(x,v-h) for x in dz])+quo(Q0,[residue(x,v-h) for x in du]));spec.append((mode,k));Hrep.append(h)
    cert=may_solve(cols,target)
    if cert is None:return (None,(min(map(val,zr)),min(map(val,ur))))
    XX=[x.copy() for x in LX];YY=[y.copy() for y in LY]
    ap=a.copy();cp=c.copy();bp=a2.copy();dp=dc.copy()
    for (j,k),h,u in zip(spec,Hrep,cert):
        if not u:continue
        u=u*t**h
        if isinstance(j,int):
            if k<4:XX[j][k]+=u
            else:YY[j][k-4]+=u
        if j=='centerA':ap[k]+=u
        if j=='centerC':cp[k]+=u
        if j=='secondA':bp[k]+=u
        if j=='deltaC':dp[k]+=u
    Lp=[outer(x,y) for x,y in zip(XX,YY)];P=fr(Lp)
    assert len(fr([list(map(lim,x)) for x in P[0]+O[0]])[1])==len(O[0])==len(P[0])
    zz=quo(P,outer(ap,cp)); uu=quo(P,add(outer(bp,cp),outer(ap,dp)))
    w0,p0=prim(zz);w1,p1=prim(uu)
    c0=[lim(x) for x in w0]; c1=[lim(x) for x in w1]
    rz=(p0==v and len(fr([R,c0])[1])==1)
    ru=(p1>v or (p1==v and len(fr([R,c1])[1])==1))
    return dict(found=rz and ru,centre_order=p0,tangent_order=p1,centre_ok=rz,tangent_ok=ru,
       local=[[[str(x) for x in a],[str(x) for x in c]] for a,c in zip(XX,YY)],
       A1=[str(x) for x in ap],A2=[str(x) for x in bp],C2=[str(x) for x in cp],C2prime=[str(x) for x in dp]), (min(map(val,zr)),min(map(val,ur)))

if __name__=='__main__':
    Q=json.loads(Path('C-FMM-1246-ALTERNATE-SMIRNOV13-TANGENT-AND-CURVATURE.json').read_text())
    W=((0,0,0,0),(0,0),(0,0),1);T=load();out=[]
    for o in Q:
        m=o['mirror'];A=[];C=[]
        for q in T:
            a,_=prim(evalnew(q[1],1,W));y,_=prim(evalnew(q[2 if not m else 0],2 if not m else 0,W))
            A.append(a if not m else tran(a));C.append(y)
        E=[outer(a,c) for a,c in zip(A,C)]
        for u in o['curvature']:
            if not u.get('solved') or u['newZ']!=999999 or u['newU']!=999999:continue
            i=u['term']-1;L0=[v for j,v in enumerate(E) if j!=i];F=fr(L0)
            X=[a.copy() for a in A];Y=[c.copy() for c in C]
            for z in u['deformation']:
                if len(z)!=4:continue
                j,k,h,c=z
                if k<4:X[j-1][k]+=vstr(c)*t**h
                else:Y[j-1][k-4]+=vstr(c)*t**h
            LX=[a for j,a in enumerate(X) if j!=i];LY=[c for j,c in enumerate(Y) if j!=i]
            P=fr([outer(a,c) for a,c in zip(LX,LY)])
            assert len(fr([list(map(lim,x)) for x in P[0]+F[0]])[1])==12
            a1,a2,c,dc=[list(map(vstr,u[q])) for q in ('tangent_A1','tangent_A2','tangent_C2','tangent_C2prime')]
            z,n=prim(quo(F,E[i]));R=list(map(lim,z));assert n<INF
            for s,V in product([0,1,-1,2,-2,K(1)/2,K(-1)/2],[1,2,3,4]):
                w,vv=calc(LX,LY,add(a1,scale(a2,s)),add(c,scale(dc,s)),a2,dc,R,V)
                if w:
                    out.append(dict(term=i+1,mirror=m,site=str(s),depth=V,details=w));print(i+1,m,str(s),V,w['found'],w['centre_order'],w['tangent_order'],flush=True)
                    if w['found']:
                        Path('C-FMM-1248-CANDIDATE-WIDTH8-25-BRIDGE-SEED.json').write_text(json.dumps(out[-1],indent=2)+'\n')
                        raise SystemExit
    Path('C-FMM-1248-STAGGERED-COLLAPSED-ARC-REPAIR.json').write_text(json.dumps(out,indent=2)+'\n')
