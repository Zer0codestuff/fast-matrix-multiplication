#!/usr/bin/env python3
"""Unlimited Laurent-pole repair in a fixed pair menu, incl order-safe cross flips."""
import F769_width8_cross_companion_LAURENT_flip_scout as F
import F763_integral_corner_LAURENT_JET_SCOUT as S
import F764_width6_CORNER_AND_WIDTH8_CHAIN_SCOUT as C
from itertools import product
from collections import defaultdict
from heapq import nlargest
import json,sys

def coeff(d,k,x,p):
 v=(d.get(k,0)+x)%p
 if v:d[k]=v
 else:d.pop(k,None)
def mix(d,e,x,p,s=0):
 for (k,i),v in e.items():coeff(d,(k,i+s),x*v,p)
def pair(A,B,p):
 Z={}
 for ((i,e),v),((j,f),w) in product(A.items(),B.items()):coeff(Z,((i,j),e+f),v*w,p)
 return Z
def terms(X,q,p):
 ij=[i for i in range(3) if i!=q]
 return [pair(t[ij[0]],t[ij[1]],p) for t in X]
def reducer(cols,skip,p):
 # Each accepted rank coordinate stores basis polynomial and original Laurent weights.
 # If a reduced column has higher vanishing order divide by ε; degree never increases.
 bases={};h=0
 for j,col in enumerate(cols):
    if j in skip:continue
    V=col.copy();W={(j,0):1}
    while V:
        d=min(e for k,e in V)
        if d:
            V={(k,e-d):v for (k,e),v in V.items()}
            W={(k,e-d):v for (k,e),v in W.items()}
        k=min(k for k,e in V if not e); u=V[k,0]
        if k not in bases:
            iv=pow(u,-1,p)
            bases[k]=({a:v*iv%p for a,v in V.items()},{a:v*iv%p for a,v in W.items()})
            break
        a,b=bases[k];mix(V,a,-u,p);mix(W,b,-u,p);h+=1
 return bases,h
def slices(q):
 Z=defaultdict(dict)
 for i,k,j in product(range(1,9),(1,2),(1,2)):
    t=[10*i+k,10*k+j,10*i+j]
    ij=tuple(t[z] for z in range(3) if z!=q)
    Z[t[q]][ij]=1
 return list(Z.items())
def apply(bases,Z,p):
 V=Z.copy();W={}
 while V:
    j=min(V)
    if j not in bases:return None
    v=V[j]; (a,b)=bases[j]
    for (i,e),c in a.items():
        if not e:coeff(V,i,-v*c,p)
    mix(W,b,v,p)
 return W
def repair(X,p,power=1):
 if len(X)<=25:return X,None
 for q in range(3):
    zz=slices(q)
    if q!=1:
        # Dirty individual output slices with long support make fastest negative tests.
        zz=sorted(zz,key=lambda t: (min(t[1]),t[0]),reverse=(q==2))
    seq=terms(X,q,p); cache={}
    for i in range(len(X)):
        B,k=reducer(seq,{i},p)
        # Exact pre-check of one independent coefficient to avoid building final tape on failure.
        A=[(row,apply(B,v,p)) for row,v in zz[:1]]
        if A[0][1] is None:continue
        for row,v in zz[1:]:
            W=apply(B,v,p)
            if W is None:break
            A.append((row,W))
        if len(A)<len(zz):continue
        new=[{} for _ in X]
        for row,w in A:
            for (j,e),x in w.items():new[j][row,e]=x
        Y=[]
        for j,t in enumerate(X):
            if new[j]:
                Y.append(t[:q]+[new[j]]+t[q+1:])
        assert len(Y)<len(X)
        return Y,dict(gone=i,mode=q,weights=A,reductions=k)
 return None,None
def search(p,n,lim):
 X=[[C.mod(Ff,p) for Ff in t] for t in C.X19]
 gl=[t for t in product((-1,0,1),repeat=4) if abs(t[0]*t[3]-t[1]*t[2])==1 and next(x for x in t if x)!=-1]
 top=nlargest(n,(F.candidate(P,T,X,p) for P,T in product(gl,repeat=2)),key=lambda t:t[0])
 init={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,9) for k,j in product((1,2),repeat=2)}
 tried=0
 for _,P,T,Y,cand in top:
    assert S.brent(Y,p)==init
    Z,re=repair(Y,p)
    if Z:
        assert S.brent(Z,p)==init
        return dict(p=p,tried=tried,result=len(Z),P=P,T=T,cross=[],repair=str(re))
    for i,j,prec in cand:
      for u,v in [(i,j),(j,i)]:
       for s in range(-2,3):
        if prec<999 and s+S.val(Y[v][0])+S.val(Y[u][2])+prec<=0:continue
        for w in (1,-1):
            W=F.flip(Y,u,v,s,w,p); tried+=1
            Z,re=repair(W,p)
            if Z:
                assert S.brent(Z,p)==init
                return dict(p=p,tried=tried,result=len(Z),P=P,T=T,cross=[u,v,s,w],repair=str(re))
            if tried>=lim:return dict(p=p,tried=tried,result=26,top=n,early_cap=True)
 return dict(p=p,tried=tried,result=26,top=n,early_cap=False)
if __name__=='__main__':print(json.dumps(search(*map(int,sys.argv[1:]))),flush=True)
