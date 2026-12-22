#!/usr/bin/env python3
"""Exact finite projection tests for the first-order F875 identity for one max-pole pair."""
from itertools import product
from fractions import Fraction as Q
import argparse
def zero(n,m): return [[0]*m for _ in range(n)]
def mm(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def cross(v):
    x,y,z=v
    return [[0,-z,y],[z,0,-x],[-y,x,0]]
def inv(a):
    n=len(a)
    A=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        pos=next((i for i in range(j,n) if A[i][j]),None)
        if pos is None: return
        A[j],A[pos]=A[pos],A[j]
        v=A[j][j]; A[j]=[x/v for x in A[j]]
        for i in range(n):
            if i==j: continue
            v=A[i][j]
            if v: A[i]=[x-v*y for x,y in zip(A[i],A[j])]
    return [r[n:] for r in A]
def block(A,i,j,z):
    for k,l in product(range(3),repeat=2): A[3*i+k][3*j+l]+=z[k][l]
def rows(params, headL,headR):
    pi=[(1,0,0),(0,1,0),(0,0,1),tuple(-x for x in params)]
    K=zero(6,6)
    for p,q in product(range(2),repeat=2): block(K,p,q,cross(pi[2*p+q]))
    J=inv(K)
    if J is None: return []
    def proj(h): return [sum(a*b for a,b in zip(h,c)) for c in zip(*pi)]
    L=cross(proj(headL)); R=cross(proj(headR))
    cols=[]
    def select(a,s,t): return [r[3*t:3*t+3] for r in a[3*s:3*s+3]]
    for b,c in product(range(2),repeat=2):
        cols.append(mm(mm(L,select(J,b,c)),R))
    for b,c,p,q,l in product(range(2),range(2),range(2),range(2),range(4)):
        cols.append([[-x for x in row] for row in mm(mm(mm(mm(L,select(J,b,p)),cross(pi[l])),select(J,q,c)),R)])
    return [[M[i][j] for M in cols] for i,j in product(range(3),repeat=2)]
def add(base,w,keep=True):
    w=list(w)
    for k,u in sorted(base.items()):
        s=w[k]
        if s: w=[a-s*b for a,b in zip(w,u)]
    if not any(w): return False,w
    k=next(i for i,x in enumerate(w) if x)
    if keep: base[k]=[Q(x)/w[k] for x in w]
    return True,w
def target(u=1,v=1):
    w=[0]*68
    w[2*v+u]=1
    for b,c in product(range(2),repeat=2): w[4+((((2*b+c)*2+c)*2+b)*4)+2*u+v]=-1
    return w
def main():
    H={'a':(1,0,0,0),'b':(0,1,0,0),'c':(0,0,1,0),'d':(0,0,0,1)}
    ap=argparse.ArgumentParser()
    ap.add_argument('--left',default='a'); ap.add_argument('--right',default='a')
    a=ap.parse_args(); base={}; n=0
    for args in product([0,1,-1,2,-2],repeat=3):
        for r in rows(args,H[a.left],H[a.right]):
            n+=1;add(base,r)
    print('types',a.left,a.right,'rows',n,'rank',len(base))
    ids=[]
    for u,v in product(range(2),repeat=2):
        alive,nv=add(base,target(u,v),False)
        print('target',u,v,'in-span',not alive,'residual',[(i,x) for i,x in enumerate(nv) if x])
        if alive:ids.append((u,v))
    print(ids)
if __name__=='__main__':main()
