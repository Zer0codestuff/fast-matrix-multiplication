#!/usr/bin/env python3
"""Pair/triple rank-one jet compression on an exact width-six border tape."""
import F763_integral_corner_LAURENT_JET_SCOUT as S
from F757_verify_width6_geometric_upper19 import *
from itertools import product,combinations
import json

X11t=[(transpose_factor(A),C,B) for A,B,C in X11]
X19=X11t+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1})) for A,B,C in X8]

def mod(F,p):
 d={}
 for k,v in F.items():
    c=v.numerator*pow(v.denominator,-1,p)%p
    if c:d[k]=c
 return d
def tensor(t,p):
 d=defaultdict(int)
 for ((i,e),u),((j,f),v),((k,g),w) in product(*(a.items() for a in t)):
    if e+f+g<=0:
        q=(i,j,k,e+f+g);d[q]=(d[q]+u*v*w)%p
 return {k:x for k,x in d.items() if x}
def sum_tensors(X,p):
 d=defaultdict(int)
 for Y in X:
    for k,v in Y.items():d[k]=(d[k]+v)%p
 return {k:v for k,v in d.items() if v}
def conv(a,b,p,L):
 c=defaultdict(int)
 for i,x in a.items():
    for j,y in b.items():
        if i+j<=L:c[i+j]=(c[i+j]+x*y)%p
 return {k:v for k,v in c.items() if v}
def inv(g,p,L):
 a=pow(g[0],-1,p);r=[a]
 for i in range(1,L+1):r.append(-a*sum(g.get(j,0)*r[i-j] for j in range(1,i+1))%p)
 return {k:x for k,x in enumerate(r) if x}
def rank1(T,p):
 if not T:return [{},{},{}]
 d=min(k[-1] for k in T);L=-d
 i,j,k,e=next(q for q in T if q[-1]==d)
 g={f-d:v for (a,b,c,f),v in T.items() if (a,b,c)==(i,j,k)}
 z=inv(g,p,L)
 q=[defaultdict(dict) for _ in range(3)]
 for (a,b,c,e),v in T.items():
    if b==j and c==k:q[0][a][e-d]=v
    if a==i and c==k:q[1][b][e-d]=v
    if a==i and b==j:q[2][c][e-d]=v
 X=[{(a,e+d):v for a,F in q[0].items() for e,v in F.items()}]
 X += [{(a,e):v for a,F in qq.items() for e,v in conv(F,z,p,L).items()} for qq in q[1:]]
 return X if tensor(X,p)==T else None

def masks(X,q,p):
 fs=[t[q] for t in X]
 ks=sorted({i for F in fs for i,e in F})
 fs += [{(i,0):1} for i in ks]
 seen=set()
 for F in fs:
    e=S.val(F);h=S.shifted(F,-e)
    for t in range(4):
        L={k:v for k,v in h.items() if k[1]<=t}
        z=tuple(sorted(L.items()))
        if z in seen:continue
        f={i:v for (i,e),v in L.items() if e==0}
        if not f or any((f.get(a,0)*f.get(b+1,0)-f.get(a+1,0)*f.get(b,0))%p for a,b in combinations([11,21,31,41,51,61],2)):continue
        seen.add(z)
        for i,v in f.items():yield L,i
def main(p):
 X=[[mod(F,p) for F in t] for t in X19];best=99;rec=None;tries=0
 for q in (0,2):
  for L,i in masks(X,q,p):
   Y=S.crop(X,q,L,i,p);tries+=1
   if len(Y)<best:best=len(Y);rec=(q,L,i,[])
   if best<=17:return best,tries,rec
   if len(Y)>19:continue
   Ts=[tensor(t,p) for t in Y]
   for width in (2,3):
    for js in combinations(range(len(Y)),width):
        Z=rank1(sum_tensors([Ts[j] for j in js],p),p)
        if Z is None:continue
        W=[t for j,t in enumerate(Y) if j not in js]+([Z] if any(Z) else [])
        if len(W)<best:
            assert S.brent(Y,p)==S.brent(W,p);best=len(W);rec=(q,L,i,[js])
        if best<=17:return best,tries,rec
        if width==2:
            for U,step in S.eliminations(W,p,0):
                if len(U)<best:
                    assert S.brent(Y,p)==S.brent(U,p);best=len(U);rec=(q,L,i,[js,step])
                if best<=17:return best,tries,rec
   for W,step in S.eliminations(Y,p,0):
       if len(W)<best:
           assert S.brent(Y,p)==S.brent(W,p);best=len(W);rec=(q,L,i,[step])
       if best<=17:return best,tries,rec
       if len(W)<=18:
           for U,step2 in S.eliminations(W,p,0):
               if len(U)<best:
                   assert S.brent(Y,p)==S.brent(U,p);best=len(U);rec=(q,L,i,[step,step2])
               if best<=17:return best,tries,rec
 return best,tries,rec
if __name__=='__main__':
 for p in (101,103):
    b,n,r=main(p);print(json.dumps({'p':p,'terms':b,'masks':n,'recipe':str(r)}),flush=True)
