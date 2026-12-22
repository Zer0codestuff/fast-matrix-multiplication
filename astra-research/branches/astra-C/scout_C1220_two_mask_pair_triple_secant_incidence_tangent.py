#!/usr/bin/env python3
"""Check dimension 150 tangent threshold in the UNFROZEN pair-triple incidence."""
from itertools import product
from collections import defaultdict, Counter
from pathlib import Path
import json
import numpy as np
from scout_C1218_two_masks_full_borel import Full,C
import scout_C1215_two_masks_triple_prolongation as S
import scout_C1210_two_ranktwo_mask_exact_flag_refinement as P

def weight(w,v):
    a={w[i] for i,x in enumerate(v) if x};assert len(a)==1
    return next(iter(a))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))

def tangent(M,E,Z,p):
    F=M.F; D=M.dims;W=M.W; pairs=C.PAIRS;trip=M.triples;Ix={q:i for i,q in enumerate(trip)}
    Z,zps=F.red(Z);zfree=sorted(set(range(len(trip)))-set(zps))
    ZW=[M.weight(q) for q in trip]; Zws=[weight(ZW,v) for v in Z]
    off=0; varW={};zvars={}
    for b in range(len(Z)):
        for k in zfree:
            u=(b,k);zvars[u]=off; varW[off]=sub(ZW[k],Zws[b]);off+=1
    rows=defaultdict(list)
    for (m,n),X in zip(pairs,E):
        X,xp=F.red(X);s=3-m-n;P2=list(product(range(D[m]),range(D[n])));free=sorted(set(range(len(P2)))-set(xp))
        WW=[plus(W[m][a],W[n][b]) for a,b in P2]; Xws=[weight(WW,v) for v in X];Q={}
        zfset=set(zfree)
        for i in range(len(X)):
            for h in free:Q[i,h]=off;varW[off]=sub(WW[h],Xws[i]);off+=1
        for z in range(len(Z)):
            for c in range(D[s]):
                idx=[]
                for a,b in P2:
                    u=[0]*3;u[m]=a;u[n]=b;u[s]=c;idx.append(Ix[tuple(u)])
                for h in free:
                    row={}
                    if idx[h] in zfset:row[zvars[z,idx[h]]]=1
                    for i,k in enumerate(xp):
                        v=X[i][h]
                        if v and idx[k] in zfset:row[zvars[z,idx[k]]]=-v
                        u=Z[z][idx[k]]
                        if u:row[Q[i,h]]=-u
                    if row:
                        w={varW[i] for i in row};assert len(w)==1
                        rows[next(iter(w))].append(row)
    bins=defaultdict(list)
    for x,w in varW.items():bins[w].append(x)
    cnt=[]
    for w,B in bins.items():
        R=np.array([[C.mod(r.get(j,0),p) for j in B] for r in rows[w]],dtype=np.int64).reshape(-1,len(B))
        k=C.rank_mod(R,p)
        cnt.append((w,len(B),len(rows[w]),k))
    return off-sum(x[-1] for x in cnt),cnt

if __name__=='__main__':
    M=Full(C.Field(0)); L=[M.envelopes(*q)[0] for q in C.PAIRS]
    known=json.loads(Path('C-FMM-1218-WIDTH4-BOTH-FULL-BOREL-R10-CHAR0.json').read_text())['surviving']
    out=[]
    for z in known:
        U,Y=P.exactE(M,L,z);pre=P.cap_from_footprints(M,U,Y)
        E=[u['basis'] for u in U]; assert all(len(e)==10 for e in E)
        for al in P.allocs(Y,P.baseline_caps(M,U,Y,pre),10):
            fail,G,free=P.contact(M,U,Y,al,pre)
            if fail:continue
            if free:
                out.append(dict(case=[z[i] for i in 'ijk'],free=free))
                print([z[i] for i in 'ijk'],'FREE',free,flush=True)
                continue
            X=[v for V in G.values() for v in V]; assert len(X)==10
            r,t=tangent(M,E,X,1009)
            out.append(dict(case=[z[i] for i in 'ijk'],dim_bound=r,rows=t))
            print([z[i] for i in 'ijk'],r,flush=True)
    Path('C-FMM-1220-WIDTH4-UNFROZEN-SECANT-INCIDENCE-TANGENT.json').write_text(json.dumps(out,indent=2)+'\n')
