#!/usr/bin/env python3
"""Cyclic packed upper-bound search for the triangle block family F718."""
from math import gcd,lcm
from fractions import Fraction
from itertools import product
from scipy.optimize import linprog
import numpy as np
import sys,json,time

def make(R,s,c,i,k):
    if k==0: # two active output bases
        w={i:(0,0),(i+c)%R:(0,1)}
        z=[((i+s)%R,(1,0)),((i-s)%R,(-1,0)),((i+c+s)%R,(1,1)),((i+c-s)%R,(-1,1))]
    else: # additional variable creates one consecutive pair
        w={i:(0,0),(i+s)%R:(1,0)}
        z=[((i-c)%R,(0,-1)),((i-c+s)%R,(1,-1))]
    return w,z
def minus(a,b):
    return a[0]-b[0],a[1]-b[1]
def neg(a):return (-a[0],-a[1])
def check(ts,labels,R,s,c):
    O={}
    for i,(w,z) in enumerate(ts):
        for p,(x,y) in w.items():O[p]=(i,x,y)
    H=[]
    for i,(w,z) in enumerate(ts):
        for p,(x,y) in z:
            if p not in O:continue
            j,a,b=O[p]
            v=np.zeros(len(ts)+2,dtype=int);v[i]+=1;v[j]-=1;v[-2]=x-a;v[-1]=y-b
            H.append(v)
    ans=linprog(np.zeros(len(ts)+2),A_ub=-np.array(H),b_ub=-np.ones(len(H)),bounds=[(None,None)]*(len(ts)+2),method='highs')
    if not ans.success:return None
    vals=[Fraction(float(x)).limit_denominator(10000) for x in ans.x]
    scale=lcm(*(x.denominator for x in vals))
    a=[int(x*scale) for x in vals]
    if not all(row@a>0 for row in H):return None
    return dict(R=R,s=s,c=c,labels=labels,weights=a)
def solve(t,maxnodes=3000000):
    R=4*t+1;full=(1<<R)-2
    stat=[0,0,0,0]
    for s in range(1,R):
      if s!=gcd(s,R):continue
      for c in range(1,R):
        if c in (s,R-s):continue
        tiles=[make(R,s,c,i,k) for k,i in product(range(2),range(R))]
        info=[(k,i) for k,i in product(range(2),range(R))]
        N=len(tiles)
        mask=[sum(1<<j for j in w) for w,z in tiles]
        ptiles=[set(i for i,m in enumerate(mask) if m&(1<<j)) for j in range(R)]
        conflicts=[set() for _ in range(N)]
        for i in range(N):
            for j in range(i,N):
                wi,zi=tiles[i];wj,zj=tiles[j]
                u=[minus(val,wj[pos]) for pos,val in zi if pos in wj]
                v=[minus(val,wi[pos]) for pos,val in zj if pos in wi]
                if bool(mask[i]&mask[j]) or any(neg(x) in v for x in u):
                    conflicts[i].add(j);conflicts[j].add(i)
        stat[0]+=1
        def rec(M,free,sel,h,k):
            stat[1]+=1
            if stat[1]>maxnodes:return None
            if not M:
                stat[2]+=1
                ans=check([tiles[i] for i in sel],[info[i] for i in sel],R,s,c)
                if ans:ans['stat']=stat
                return ans
            vv=[free&ptiles[j] for j in range(1,R) if M>>j&1]
            vv=min(vv,key=len)
            for i in sorted(vv):
                if (i<R and not h) or (i>=R and not k):continue
                ans=rec(M^mask[i],free-conflicts[i],sel+[i],h-int(i<R),k-int(i>=R))
                if ans:return ans
            return None
        ans=rec(full,{i for i in range(N) if not mask[i]&1},[],t,t)
        if ans:return ans
        if stat[1]>maxnodes:return dict(t=t,stat=stat,capped=True)
    return dict(t=t,stat=stat,complete=True,no_witness=True)
if __name__=='__main__':
    for t in map(int,sys.argv[1:]):print(json.dumps(solve(t)),flush=True)
