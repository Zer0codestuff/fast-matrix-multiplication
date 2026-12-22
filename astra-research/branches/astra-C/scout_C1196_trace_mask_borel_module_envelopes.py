#!/usr/bin/env python3
"""Exact Borel-envelope attack on trace-cut M22,3 border8 (4×5×6)."""
from itertools import product,combinations
from fractions import Fraction as Q
from collections import defaultdict, Counter
from pathlib import Path
import json,sys
from verify_C1160_octonion_local_compression import rat_rref,rank
from scout_C1195_width3_rank_two_mask_borel_pair_weights import init

W,T=init(); dims=list(map(len,W)); AA=list(product(range(2),repeat=2)); BB=[(0,0),(0,1),(1,0),(0,2),(1,2)]; CC=list(product(range(2),range(3)))

def eye(n):return [[int(i==j) for i in range(n)] for j in range(n)]
def act(m,g,i):
 if m==0:
    x,k=AA[i]
    if g==0:return {AA.index((1,k)):-1} if x==0 else {}
    return {AA.index((x,0)):1} if k==1 else {}
 if m==2:
    x,j=CC[i]
    if g==0:return {CC.index((0,j)):1} if x==1 else {}
    return {CC.index((x,1)):-1} if j==0 else {}
 if g==0:return {}
 k,j=BB[i]; R=defaultdict(int)
 def add(z,v):
    if z==(1,1):R[0]-=v
    else:R[BB.index(z)]+=v
 if k==0:add((1,j),-1)
 if j==1:add((k,0),1)
 return {i:x for i,x in R.items() if x}

def check():
 for g in range(2):
    V=defaultdict(int)
    for *q,s in T:
        for m in range(3):
            for i,u in act(m,g,q[m]).items():
                qq=list(q);qq[m]=i;V[tuple(qq)]+=u*s
    assert not any(V.values()),V

def nullR(M,n):
 if not M:return eye(n)
 E,ps=rat_rref(M);B=[]
 for j in sorted(set(range(n))-set(ps)):
    v=[Q(0)]*n;v[j]=Q(1)
    for i,k in enumerate(ps):v[k]=-E[i][j]
    B.append(v)
 return B

def lin(row,B):return [sum(a*b for a,b in zip(row,c)) for c in zip(*B)] if len(row) else []

def elem(v,x):return [z+x*y for z,y in zip(v,x)]

def make(m,n):
 s=3-m-n;d=dims[m]*dims[n];P=list(product(range(dims[m]),range(dims[n])));J={z:i for i,z in enumerate(P)}
 bb=[]
 for v in range(dims[s]):bb.append([sum(q[-1] for q in T if q[m]==i and q[n]==j and q[s]==v) for i,j in P])
 # Weight-homogeneous native rows; RREF in global coordinate order cannot mix distinct weights.
 R,ps=rat_rref(bb);R=R[:len(ps)];fs=sorted(set(range(d))-set(ps));
 def proj(x):return [x[j]-sum(x[k]*R[i][j] for i,k in enumerate(ps)) for j in fs]
 def lift(v):
    a=[Q(0)]*d
    for j,k in enumerate(fs):a[k]=v[j]
    return a
 weights=[];ww={}
 for h,i in enumerate(fs):
    a,b=P[i];w=tuple(x+y for x,y in zip(W[m][a],W[n][b]));weights.append(w);ww.setdefault(w,[]).append(h)
 EV=[]
 for g in range(2):
    qq=[]
    for i in fs:
        a,b=P[i];x=[Q(0)]*d
        for k,c in act(m,g,a).items():x[J[k,b]]+=c
        for k,c in act(n,g,b).items():x[J[a,k]]+=c
        qq.append(proj(x))
    EV.append(qq)
 return R,fs,weights,ww,EV,lift

def envelopes(m,n,relax=True):
 R,free,V,weights,E,lift=make(m,n);ordered=sorted(weights,key=lambda w:-(w[0]-w[1]+w[2]-w[3]));q=len(free); budget=8-len(R)
 blocks=[weights[w] for w in ordered];opts=[];seen=set()
 # all multiplicity allocations represented as a multiset of selected coordinate indices.
 for C in combinations(range(q),budget):
    r=Counter(V[j] for j in C);k=tuple(r[w] for w in ordered)
    if k in seen:continue
    seen.add(k);S={};Z=[];parts=[];exact=True
    for j,inds in enumerate(blocks):
        if k[j]==0:continue
        w=ordered[j];constraints=[]
        for g in range(2):
            ww=list(w);ww[2*g]+=1;ww[2*g+1]-=1;ww=tuple(ww)
            if ww not in weights:continue
            target=weights[ww];v=S.get(ww,[]);N=nullR(v,len(target))
            for f in N:constraints.append([sum(a*E[g][i][idx] for a,idx in zip(f,target)) for i in inds])
        N=nullR(constraints,len(inds));
        if len(N)<k[j]:break
        if len(N)>k[j]:exact=False
        S[w]=N;parts.append((j,k[j],len(N)))
        for a in N:
            h=[Q(0)]*q
            for u,ii in zip(a,inds):h[ii]=u
            Z.append(lift(h))
    else:
        opts.append(dict(allocation=k,parts=parts,base=R+Z,exact=exact,weight_order=ordered))
 return opts,len(seen)

if __name__=='__main__':
 check(); out={}
 for m,n in ((0,1),(0,2),(1,2)):
    opts,S=envelopes(m,n);print(m,n,'allocations',S,'Borel feasible enlarged',len(opts),'exact',sum(w['exact'] for w in opts),Counter((len(w['base']),w['exact']) for w in opts),flush=True)
    out[f'{m}{n}']=opts
 Path('C-FMM-1196-WIDTH3-TRACE-MASK-BOREL-ENVELOPES.json').write_text(json.dumps(out,default=str,indent=2)+'\n')
