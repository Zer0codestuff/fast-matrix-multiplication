#!/usr/bin/env python3
"""Degree-bounded central-series tensor packing on one matching, ordered M2 data."""
from itertools import product
from pathlib import Path
from random import Random
from collections import defaultdict
import json

def run(ns,bs,mod):
    rng=Random(6208822+mod)
    def xsum(x):
        a,b,c,d=0,0,0,0
        for e,f,g,h in x:a+=e;b+=f;c+=g;d+=h
        return (a%mod,b%mod,c%mod,d%mod)
    sc=lambda c,x:tuple(c*a%mod for a in x)
    MM=lambda a,b:tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%mod for i,j in product(range(2),repeat=2))
    rs=tuple(n+b-1 for n,b in zip(ns,bs))
    Ls=tuple((n-1)**2+2*(n-1)*(b-1)+1 for n,b in zip(ns,bs))
    Cs=tuple((r-1)*(L+r) for r,L in zip(rs,Ls))
    B=sum(Cs)
    zero=(0,)*4
    def addint(dic,i,c):
        if i<=B: dic[i]=(dic.get(i,0)+c)%mod
    def intprod(a,b):
        d={}
        for (i,u),(j,v) in product(a.items(),b.items()):addint(d,i+j,u*v)
        return {i:c for i,c in d.items() if c}
    def addmatrix(dic,i,c):
        if i<=B:dic[i]=xsum((dic.get(i,zero),c))
    def matrixprod(a,b):
        d={}
        for (i,u),(j,v) in product(a.items(),b.items()):
            if i+j<=B:addmatrix(d,i+j,MM(u,v))
        return {i:c for i,c in d.items() if c!=zero}
    def scalarprod(a,b):
        d={}
        for (i,u),(j,v) in product(a.items(),b.items()):
            if i+j<=B:addmatrix(d,i+j,sc(u,v))
        return {i:c for i,c in d.items() if c!=zero}
    def decoder_axis(n,r,b,L,C):
        out={}
        for h in range(r):
            arr=[{0:1}]+[{} for l in range(r-1)]
            expo=0;sign=1
            inv={0:1}
            for j in range(r):
                if j==h:continue
                newer=[{} for l in range(r)]
                for d,v in enumerate(arr):
                    for α,β in v.items():
                        if d+1<r:addint(newer[d+1],α,β)
                        addint(newer[d],α+L+j,-β)
                arr=newer
                expo+=L+min(h,j)
                sign*=(-1 if h>j else 1)
                step=abs(h-j)
                inv=intprod(inv,{x:1 for x in range(0,B+1,step)})
            for a in range(n):
                off=C+a*a-expo
                assert off>=0
                out[a,h]={deg:sign*val%mod for deg,val in
                           intprod(arr[a+b-1],intprod(inv,{off:1})).items()}
        return out
    Ds=[decoder_axis(*args) for args in zip(ns,rs,bs,Ls,Cs)]
    positions=list(product(*(range(n) for n in ns)))
    lanes=list(product(*(range(b) for b in bs)))
    pts=list(product(*(range(r) for r in rs)))
    av={x:tuple(rng.randrange(mod) for _ in range(4)) for x in product(positions,lanes)}
    bv={x:tuple(rng.randrange(mod) for _ in range(4)) for x in product(positions,lanes)}
    assert any(MM(av[i],bv[i])!=MM(bv[i],av[i]) for i in av)
    bank={(i,l,j,m):MM(av[i,l],bv[j,m])
          for (i,l),(j,m) in product(av,bv) if i!=j}
    corrected={}
    used=0
    for g in pts:
        wa={}
        wb={}
        for i,l in av:
            a=sum((L+h)*(v+x)-v*v-2*v*x for L,h,v,x in zip(Ls,g,i,l))
            b=sum((L+h)*(d-1-x)+2*v*x for L,h,v,x,d in zip(Ls,g,i,l,bs))
            assert a>=0 and b>=0
            wa[i,l]=a;wb[i,l]=b
        polA={};polB={}
        for z in av:addmatrix(polA,wa[z],av[z]);addmatrix(polB,wb[z],bv[z])
        got=matrixprod(polA,polB)
        for (i,l,j,m),v in bank.items():
            expo=wa[i,l]+wb[j,m]
            if expo<=B:addmatrix(got,expo,sc(-1,v));used+=1
        check={}
        for i,l,m in product(positions,lanes,lanes):
            expo=wa[i,l]+wb[i,m]
            addmatrix(check,expo,MM(av[i,l],bv[i,m]))
        got={i:c for i,c in got.items() if c!=zero}
        check={i:c for i,c in check.items() if c!=zero}
        assert got==check
        corrected[g]=got
    for a in positions:
        answer={}
        for g in pts:
            dec={0:1}
            for j in range(len(ns)):dec=intprod(dec,Ds[j][a[j],g[j]])
            for i,c in scalarprod(dec,corrected[g]).items():addmatrix(answer,i,c)
        assert not any(c!=zero and i<B for i,c in answer.items())
        assert answer.get(B,zero)==xsum(MM(av[a,l],bv[a,l]) for l in lanes)
    return dict(pos_shape=ns,lane_shape=bs,data_ring=f'M2(Z/{mod})',
                truncation_order=B,paid_aux_products=len(pts),
                finite_bank_keys=len(bank),nontruncated_bank_uses=used,
                verified_corrected_series=len(pts),exact_base_outputs=len(positions))

out=[run(n,b,p) for n,b in [((2,2),(2,2)),((2,3),(2,2)),((2,2,2),(2,1,2)),((3,4),(2,2))]
     for p in (2,6,15)]
Path(__file__).with_name('RR-TENSORIZED-LOW-PRECISION-EXACT-WORK-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

