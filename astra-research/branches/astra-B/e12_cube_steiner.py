"""Minimum one-arc-difference Steiner circuit for the eight ordinary cube forms."""
from itertools import product
from heapq import heappush,heappop,heapify
from pathlib import Path
import json
from e12_triangle_local_audit import row

def sign(x):return -1 if x<0 else 1
def canon(a):
 s=sign(next((u for u in a if u),1));return tuple(s*u for u in a)
def pat(b,e):return tuple((j+1)*v for h in range(3) for j in range(4) if (v:=b[3*j+h]))
def targets(z):
    R=[]
    for b,a,c in ((0,2,1),(3,1,2)):
        for k in range(3):
            i,j,l=k,(k+1)%3,(k+2)%3
            args=((a,j,1),(c,l,1),(b,i,-1)) if z==0 else ((a,i,1),(c,j,1),(b,l,-1)) if z==1 else ((a,l,1),(c,i,1),(b,j,-1))
            R.append(canon(pat(row(args),None)))
        R.append(canon((b+1,)*3))
    return R
A=sorted({canon(v) for v in product(range(-4,5),repeat=3)});I={v:i for i,v in enumerate(A)};N=len(A)
def adj(v):
 w=sum(bool(x) for x in v);res=set()
 for j in range(3):
    for u in range(-4,5):
        if u==v[j]:continue
        q=canon(v[:j]+(u,)+v[j+1:]);m=sum(bool(x) for x in q)
        cost=int(max(w,m)>1)
        if q!=v:res.add((I[q],cost))
 return tuple(sorted(res))
R=list(map(adj,A))

def solve(z):
 T=[I[v] for v in targets(z)];J=[I[(0,0,0)],*T];h=len(J)
 D=[[1000]*N for _ in range(1<<h)];P=[[None]*N for _ in range(1<<h)]
 for j,u in enumerate(J):D[1<<j][u]=0
 for b in range(1,1<<h):
    x=D[b];p=P[b];s=(b-1)&b
    while s:
        if s<b^s:
            y,w=D[s],D[b^s]
            for i in range(N):
                n=y[i]+w[i]
                if n<x[i]:x[i]=n;p[i]=(s,b^s)
        s=(s-1)&b
    H=[(v,i) for i,v in enumerate(x) if v<1000];heapify(H)
    while H:
        c,u=heappop(H)
        if c!=x[u]:continue
        for v,w in R[u]:
            d=c+w
            if d<x[v]:x[v]=d;p[v]=(u,);heappush(H,(d,v))
 def trace(b,u):
    p=P[b][u]
    if p is None:return
    if len(p)==2:
        for x in p:trace(x,u)
    else:
        v,=p;edges.add(tuple(sorted((u,v))));trace(b,v)
 b=(1<<h)-1;opt=min(D[b]);root=D[b].index(opt);edges=set();trace(b,root)
 paid=sum(dict(R[u])[v] for u,v in edges);assert paid==opt
 return dict(phase=z,targets=targets(z),optimal_gates=opt,size=N,edges=[(A[u],A[v],dict(R[u])[v]) for u,v in sorted(edges)])
if __name__=='__main__':
    d=[solve(z) for z in range(3)];print([(q['phase'],q['optimal_gates']) for q in d],flush=True)
    Path('E12-STEINER-ONE-ARC.json').write_text(json.dumps(d,indent=2)+'\n')
