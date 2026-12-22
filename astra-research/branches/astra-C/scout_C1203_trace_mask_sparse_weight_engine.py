#!/usr/bin/env python3
"""Sparse weight-block engine for the trace-mask Borel envelope compatibility test."""
from collections import defaultdict
from itertools import product
import argparse,json,time
from pathlib import Path
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from verify_C1201_trace_mask_weight_block_acceleration import rrefN
from scout_C1202_trace_mask_generic_width_borel import Model


def wk(w,z):return tuple(x+y for x,y in zip(w,z))
def pairgroups(M,s):
 i,j=s;P=list(product(range(M.dims[i]),range(M.dims[j])));W=[wk(M.W[i][a],M.W[j][b]) for a,b in P];G=defaultdict(list)
 for k,w in enumerate(W):G[w].append(k)
 return P,W,dict(G)

def dual_patterns(M,E,side,p):
 P,W,G=pairgroups(M,side);D={k:{} for k in G};R={k:[] for k in G};I=[];rref=M.F.red
 for x in E:
    bb=defaultdict(list)
    for v in x['basis']:
        inds=[i for i,u in enumerate(v) if u];w=W[inds[0]];assert all(W[i]==w for i in inds)
        bb[w].append([v[i] for i in G[w]])
    z={}
    for w,g in G.items():
        u=tuple(map(tuple,rref(bb.get(w,[]))[0]));L=D[w]
        if u not in L:
            L[u]=len(L);Q=M.F.null(list(u),len(g));R[w].append(np.array([[C.mod(a,p) for a in v] for v in Q],dtype=np.int64).reshape(-1,len(g)))
        z[w]=L[u]
    I.append(z)
 return dict(coords=P,weights=W,blocks=G,ann=R,index=I,side=side)

def prepare(M,matrix,groups,R,p):
 i,j=R['side']; k=3-i-j; lookup={v:x for x,v in enumerate(M.triples)};ans=[];pats=[]
 for w,S in groups.items():
    rel=[];Z=[]
    for c,u in enumerate(M.W[k]):
        z=tuple(a-b for a,b in zip(w,u));
        if z not in R['blocks']:continue
        rr=[]
        for r in R['blocks'][z]:
            v=[0]*3;v[i],v[j]=R['coords'][r];v[k]=c;rr.append(lookup[tuple(v)])
        G=matrix[np.ix_(rr,S)];
        if not G.any():continue
        rel.append(z); Z.append([A@G%p for A in R['ann'][z]])
    ids=[];B=[];seen={};
    for I in R['index']:
        key=tuple(I[z] for z in rel)
        if key not in seen:
            X=np.concatenate([a[k] for a,k in zip(Z,key)],axis=0) if Z else np.zeros((0,len(S)),dtype=np.int64)
            seen[key]=len(seen); B.append(rrefN(X,p))
        ids.append(seen[key])
    ans.append(ids);pats.append(B)
 return np.array(ans,dtype=np.int64).T,pats

def test(M,r):
 F=M.F;q=F.p or 1009;S=[M.envelopes(*s) for s in C.PAIRS];LL=[v[0] for v in S]
 print('dims',M.dims,'floor candidate',r,'characteristic',F.p,'envelopes',[len(z) for z in LL],flush=True)
 R1,R2=[dual_patterns(M,z,s,q) for z,s in zip(LL[1:],C.PAIRS[1:])];out=[];tab=[]
 for i,A in enumerate(LL[0]):
    B=M.startAB(A['basis']);BM=np.array([[C.mod(x,q) for x in R] for R in B],dtype=np.int64).T;I={}
    for j,u in enumerate(B):
        wt={M.weight(x) for x,z in zip(M.triples,u) if z};assert len(wt)==1;I.setdefault(wt.pop(),[]).append(j)
    n=list(map(len,I.values()));a,AX=prepare(M,BM,I,R1,q); b,BX=prepare(M,BM,I,R2,q)
    T=np.zeros((len(a),len(b)),dtype=np.uint16)
    for l in range(len(n)):
        K=np.array([ [ n[l]-C.rank_mod(np.concatenate([P,Q],axis=0),q) for Q in BX[l]] for P in AX[l]],dtype=np.uint16);T+=K[a[:,l,None],b[None,:,l]]
    d=int((T>=r).sum()); print('AB',i,'max',int(T.max()),'unrefined survivors',d,flush=True)
    tab.append(dict(i=i,max=int(T.max()),cases=d));
    for j,k in np.argwhere(T>=r):out.append(dict(i=i,j=int(j),k=int(k),dim=int(T[j,k])))
 return dict(dims=M.dims,r=r,characteristic=F.p,stats=tab,surviving=out)

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--p',type=int,default=0);pa.add_argument('--width',type=int,default=4);pa.add_argument('--r',type=int,default=11);pa.add_argument('--negative',action='store_true');a=pa.parse_args()
 F=C.Field(a.p);M=(C.Model(F,a.negative) if a.width==3 and a.r==8 else Model(F,a.width,a.r));Z=test(M,a.r)
 Path(f'C-FMM-1203-WIDTH{a.width}-TRACE-MASK-JOINT-R{a.r}-CHAR{a.p}'+('-CONTROL' if a.negative else '')+'.json').write_text(json.dumps(Z,indent=2)+'\n')
