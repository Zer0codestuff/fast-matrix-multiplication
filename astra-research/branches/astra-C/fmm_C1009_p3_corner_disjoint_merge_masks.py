#!/usr/bin/env python3
"""Signed width4 F3 corner scout: disjoint merge targets with sparse ghost cancellation."""
from collections import defaultdict, Counter
from itertools import product,combinations
import numpy as np
import sys,json
p=int(sys.argv[1])if len(sys.argv)>1 else 3
assert p in (2,3)
ids=([12,13,14,21,22,23,24],[11,12,21,22,31,32,41,42],[11,12,21,22])
idx=list(product(*ids))
T=[(a,b,c)for a,b,c in idx if a%10==b//10 and a//10==c//10 and b%10==c%10]
Tindex={k:1<<i for i,k in enumerate(T)}
def weights(W):
 R,t,s2,s3,s4=W
 S=(0,s2,s3,s4)
 return tuple({i:x(i)for i in L}for x,L in zip((
 lambda a:(a//10-1)*R+S[a%10-1],
 lambda b:(b%10-1)*t-S[b//10-1],
 lambda c:-(c//10-1)*R-(c%10-1)*t),ids))
def gen(W,gcap=4):
 ww=weights(W)
 G={q:1<<i for i,q in enumerate(k for k in idx if k not in Tindex and sum(ww[j][x]for j,x in enumerate(k))<=0)}
 ans={}
 for size in (2,3,4):
    perm=set()
    for ch in combinations(T,size):
        L=tuple(tuple(sorted({q[j]for q in ch}))for j in range(3))
        if L in perm:continue
        perm.add(L)
        Ls=tuple({x:i for i,x in enumerate(ell)}for ell in L)
        cover=[]
        marked=0
        for q in product(*L):
            mask=Tindex.get(q,0)
            if mask:
                cover.append((tuple(Ls[j][x]for j,x in enumerate(q)),mask,1))
                marked|=mask
            elif q in G:cover.append((tuple(Ls[j][x]for j,x in enumerate(q)),G[q],0))
        c=marked.bit_count()
        if c<2:continue
        g=len(cover)-c
        if g>gcap:continue
        for k in product(*(product(range(1,p),repeat=len(J)-(j<2))for j,J in enumerate(L))):
            S=tuple((1,)+q if j<2 else q for j,q in enumerate(k))
            ok=True
            gh=[0,0]
            for (i,j,l),m,h in cover:
                z=(S[0][i]*S[1][j]*S[2][l])%p
                if h and z!=1:ok=False;break
                if not h:gh[z-1]|=m
            if ok:ans.setdefault((marked,tuple(gh)),tuple(dict(zip(F,s))for F,s in zip(L,S)))
 return ans,len(G)

def find(W):
 ans,n=gen(W)
 mask=(1<<n)-1
 def add(A,B):
    a0,a1=A;b0,b1=B
    if p==2:return (a0^b0,0)
    an=(a0|a1)^mask;bn=(b0|b1)^mask
    return ((a0&bn)|(a1&b1)|(an&b0),(a1&bn)|(a0&b0)|(an&b1))
 neg=lambda g:g if p==2 else g[::-1]
 print("weights",W,"candidates",len(ans),"hist",Counter((s.bit_count(),(g[0]|g[1]).bit_count())for s,g in ans),flush=True)
 M=defaultdict(list);P=defaultdict(list)
 for s,g in ans:
    M[g].append(s)
    if any(g):
        for i in range(n):
            if (g[0]|g[1])>>i&1:P[i].append((s,g))
 for s,g in ans:
    if not any(g) and s.bit_count()>=4:return [(s,g)],ans
    for t in M.get(neg(g),[]):
        if not s&t and s.bit_count()+t.bit_count()>=5:return [(s,g),(t,neg(g))],ans
 for s,g in ans:
    group=P[((g[0]|g[1])&-(g[0]|g[1])).bit_length()-1]if any(g)else ans
    for t,h in group:
        if s&t:continue
        k=neg(add(g,h))
        for u in M.get(k,[]):
            if not (s|t)&u and (s|t|u).bit_count()>=6:return [(s,g),(t,h),(u,k)],ans
 return None,ans

Ws=[(0,2,0,3,2),(4,1,2,3,5),(4,2,1,4,5),(-1,21,1,32,21),(-2,1,-4,-2,3),(1,3,-3,4,5),
    (-1,0,1,3,3),(1,1,-2,3,3),(-1,0,-2,0,2),(-2,4,-3,-2,1)]
for W in Ws:
 hit,db=find(W)
 if hit:
    M=sum(x for x,g in hit)
    F=[db[t]for t in hit]
    for i,tri in enumerate(T):
        if not M>>i&1:F.append(tuple({j:1}for j in tri))
    assert len(F)<=11
    with open(f"C-FMM-1009-width4-corner-F{p}-witness.json","w")as f:json.dump({"weights":W,"terms":F},f)
    print("FOUND",W,len(F),F,flush=True)
    sys.exit(0)
print("NO HIT IN SCOPE")
