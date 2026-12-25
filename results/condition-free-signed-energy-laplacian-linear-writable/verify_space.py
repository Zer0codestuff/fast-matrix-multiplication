#!/usr/bin/env python3
from fractions import Fraction as F
import random,json
from collections import Counter,defaultdict
rng=random.Random(6322526);C=Counter()
def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def mv(A,x):return [dot(r,x) for r in A]
def quad(A,x):return dot(x,mv(A,x))
def inv(A):
    n=len(A);a=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j]);a[j],a[k]=a[k],a[j]
        d=a[j][j];a[j]=[x/d for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                q=a[i][j];a[i]=[x-q*y for x,y in zip(a[i],a[j])]
    return [r[n:] for r in a]
def p4(j):return F(4)**j
class UF:
    def __init__(self,n):self.p=list(range(n))
    def root(self,v):
        while self.p[v]!=v:
            self.p[v]=self.p[self.p[v]];v=self.p[v]
        return v
    def add(self,u,v):
        u,v=self.root(u),self.root(v)
        if u!=v:self.p[u]=v;return True
        return False

# Exact factor arithmetic and binary stack merge/work ledgers.
for m in list(range(1,100))+[256,1023,1024,32769]:
    for N in [1,2,7,30,67]:
        stack={};h=(m+1).bit_length();rho=F(1,64*h);leaves=(m+N-1)//N
        for k in range(leaves):
            lev=0;sz=1
            while lev in stack:
                sz+=stack.pop(lev);lev+=1;C['binary_merges']+=1
                assert sz==2**lev
            stack[lev]=sz;assert len(stack)<=h
        assert sum(stack.values())==leaves
        assert (1-rho)**h>=F(7,8) and (1+rho)**h<=F(9,8)
        C['stack_ledgers']+=1
# Exact simultaneous raw passes and middle-tree component accounting.
for case in range(90):
    n=rng.randrange(3,10)
    E=[]
    for i in range(1,n):E.append((i,rng.randrange(i),rng.choice([-300,-8,-2,0,1,7,200])))
    for _ in range(rng.randrange(1,2*n)):
        u,v=rng.sample(range(n),2);E.append((u,v,rng.choice([-350,-5,1,4,50,300])))
    f=UF(n);T=[]
    for u,v,j in sorted(E,key=lambda e:e[2],reverse=True):
        if f.add(u,v):T.append((u,v,j))
    bins=sorted({j for _,_,j in T});P=10
    labels={};kept={};verts={};matvec={};xs={}
    for b in bins:
        f=UF(n)
        for u,v,j in T:
            if j>b+P:f.add(u,v)
        lab=[f.root(i) for i in range(n)];labels[b]=lab
        middleT=[(lab[u],lab[v]) for u,v,j in T if b-P<=j<=b+P and lab[u]!=lab[v]]
        middle=[(lab[u],lab[v],p4(j-b)) for u,v,j in E if b-P<=j<=b+P and lab[u]!=lab[v]]
        V={i for u,v in middleT for i in (u,v)}
        assert V=={i for u,v,w in middle for i in (u,v)}
        # Same component connectivity after contracting strong tree edges.
        ft=UF(n);fg=UF(n)
        for u,v in middleT:ft.add(u,v)
        for u,v,w in middle:fg.add(u,v)
        assert all((ft.root(u)==ft.root(v))==(fg.root(u)==fg.root(v)) for u in V for v in V)
        kept[b]=middle;verts[b]=V;xs[b]={i:F(rng.randint(-9,9),5) for i in V}
        matvec[b]={i:F(0) for i in V}
    assert sum(map(len,verts.values()))<=2*(n-1)*(2*P+1)
    assert sum(map(len,kept.values()))<=len(E)*(2*P+1)
    for u,v,j in E: # one literal shared raw pass
        for b in bins:
            if not b-P<=j<=b+P:continue
            i,k=labels[b][u],labels[b][v]
            if i==k:continue
            val=p4(j-b)*(xs[b][i]-xs[b][k])
            matvec[b][i]+=val;matvec[b][k]-=val
            C['streamed_occurrences']+=1
    for b in bins:
        direct={i:F(0) for i in verts[b]}
        for i,k,w in kept[b]:
            val=w*(xs[b][i]-xs[b][k]);direct[i]+=val;direct[k]-=val
        assert direct==matvec[b]
        C['simultaneous_action_coords']+=len(direct)
# Exact Richardson contraction on sparsified-like edge reweighting.
for _ in range(70):
    n=rng.randrange(2,8);A=[[F(0) for i in range(n-1)] for j in range(n-1)];M=[[F(0) for i in range(n-1)] for j in range(n-1)]
    E=[(i,rng.randrange(i),p4(rng.randrange(-3,4))) for i in range(1,n)]
    for _ in range(n):
        u,v=rng.sample(range(n),2);E.append((u,v,p4(rng.randrange(-3,4))))
    for u,v,w in E:
        a=[int(t==u)-int(t==v) for t in range(1,n)]
        scale=F(rng.randrange(7,10),8)
        for i in range(n-1):
            for j in range(n-1):
                A[i][j]+=w*a[i]*a[j];M[i][j]+=scale*w*a[i]*a[j]
    K=inv(M);err=[F(rng.randint(-8,8),3) for _ in range(n-1)]
    for k in range(5):
        e2=[a-b/2 for a,b in zip(err,mv(K,mv(A,err)))]
        assert quad(A,e2)<=F(25,81)*quad(A,err)
        err=e2;C['richardson_energy_steps']+=1
print(json.dumps(dict(sorted(C.items())),indent=2))
