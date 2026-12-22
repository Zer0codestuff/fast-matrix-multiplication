#!/usr/bin/env python3
"""Geometric border scout via one cyclic packed polynomial product; no witness from floats alone."""
from itertools import product
from math import gcd,lcm
from fractions import Fraction
from functools import lru_cache
import random,json,sys
import numpy as np
from scipy.optimize import linprog
D=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def subtract(x,y):return tuple(a-b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def local(R,u,v,d,k,shift):
    A=(0,-u,d,d-v)
    # Free valuation of input 1 in an unmerged packet; the return marks it.
    delta=-1 if shift==u else (0 if shift==v else 2)
    B=[(0,0,0,0),(-1,0,0,0) if shift==u else (0,1,-1,0) if shift==v else (0,0,0,1)]
    want={};bad=[]
    for i,j,z in product(range(2),repeat=3):
        at=(k+A[2*i+j]+shift*z)%R
        v0=plus((*D[2*i+j],0),B[z])
        if j==z:
            if at in want and want[at]!=(i,v0):
                return None
            want[at]=(i,v0)
        else:bad.append((at,v0))
    return want,bad
def compat(T,U,i,j):
    W,Z=T; V,Y=U
    A=[subtract(s,V[p][1]) for p,s in Z if p in V]
    B=[subtract(s,W[p][1]) for p,s in Y if p in W]
    if i==j:
        if (0,0,0,0) in A:return None
    elif any(neg(x) in B for x in A):return None
    return (A,B)
def feasible(T,ids):
    n=len(ids);cs=[]
    for h,i in enumerate(ids):
        W,Z=T[i]
        for j,k in enumerate(ids):
            V,Y=T[k]
            for p,x in Z:
                if p not in V:continue
                c=list(subtract(x,V[p][1]))+[0]*n
                c[4+h]+=1;c[4+j]-=1
                cs.append(c)
    if not cs:return [0]*(4+n)
    ans=linprog(np.zeros(4+n),A_ub=-np.array(cs),b_ub=-np.ones(len(cs)),bounds=[(None,None)]*(4+n),method='highs')
    if not ans.success:return None
    rat=[Fraction(float(x)).limit_denominator(10000) for x in ans.x]
    sc=lcm(*(x.denominator for x in rat));ints=[int(x*sc) for x in rat]
    if not all(sum(c*x for c,x in zip(w,ints))>0 for w in cs):return None
    return ints
def solve(t,maxshots,mode,seed=23531):
    R=3*t+1;rng=random.Random(seed)
    opts=[(u,v,d) for u,v,d in product(range(1,R),repeat=3) if u!=v and u<=gcd(u,R)]
    if mode=='double': opts=[(u,u,d) for u in range(1,R) if u<=gcd(u,R) for d in range(1,R)]
    rng.shuffle(opts);stats=[0,0,0,0]
    for u,v,d in opts[:maxshots]:
        stats[0]+=1
        raw=[];labels=[];mask=[]
        for shift in range(1,R):
            if mode=='merged' and shift not in (u,v):continue
            for k in range(R):
                T=local(R,u,v,d,k,shift)
                if T is None or compat(T,T,0,0) is None:continue
                W,Z=T
                if mode=='merged' and 0 in W:continue
                raw.append(T);labels.append((k,shift));mask.append(sum(1<<j for j in W))
        avail=[set() for _ in range(R)]
        for i,m in enumerate(mask):
            for j in range(R):
                if m>>j&1:avail[j].add(i)
        N=len(raw); conf=[]
        for i,T in enumerate(raw):
            co=set()
            for j,U in enumerate(raw):
                if mask[i]&mask[j] or compat(T,U,i,j) is None:co.add(j)
            conf.append(co)
        wanted=(1<<R)-1 if mode!='merged' else ((1<<R)-2)
        def search(free,M,ids):
            stats[1]+=1
            if len(ids)==t:
                if M:return None
                stats[2]+=1
                x=feasible(raw,ids)
                if x is None:return None
                return dict(t=t,R=R,u=u,v=v,d=d,mode=mode,tiles=[labels[i] for i in ids],ints=x,stats=stats)
            rem=t-len(ids)
            if M.bit_count()<2*rem or M.bit_count()>4*rem:return None
            res=[free&avail[j] for j in range(R) if M>>j&1]
            if not res:return None
            nxt=min(res,key=len)
            for i in sorted(nxt):
                y=search(free-conf[i],M^mask[i],ids+[i])
                if y:return y
            return None
        if mode=='one_unmerged':
            tos=[i for i,(k,h) in enumerate(labels) if k==0 and h not in (u,v) and mask[i].bit_count()==4]
            for i in tos:
                allowed={j for j,k in enumerate(mask) if k.bit_count()==3 and j not in conf[i]}
                x=search(allowed,wanted^mask[i],[i])
                if x:return x
        else:
            x=search(set(range(N)),wanted,[])
            if x:return x
    return dict(t=t,R=R,mode=mode,stats=stats,no_witness=True,totalopts=len(opts))
if __name__=='__main__':
    a=[int(s) for s in sys.argv[1:]]
    for t in a:
        for mode in ('merged','one_unmerged','double'):
            print(json.dumps(solve(t,200000 if t<=4 else 2000,mode)),flush=True)
