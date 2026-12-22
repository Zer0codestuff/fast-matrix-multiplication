#!/usr/bin/env python3
"""Explore order-safe cross-width flips in the 19+7 Laurent tape; exact finite field."""
import F763_integral_corner_LAURENT_JET_SCOUT as S
import F764_width6_CORNER_AND_WIDTH8_CHAIN_SCOUT as C6
from F757_verify_width6_geometric_upper19 import *
from heapq import nlargest
import json,sys

SS=fromoutputs(["11,0,1 22,0,1","21,0,1 22,0,1","11,0,1","22,0,1","11,0,1 12,0,1","21,0,1 11,0,-1","12,0,1 22,0,-1"],
["11,0,1 22,0,1","11,0,1","12,0,1 22,0,-1","21,0,1 11,0,-1","22,0,1","11,0,1 12,0,1","21,0,1 22,0,1"],
{11:"1,0,1 4,0,1 5,0,-1 7,0,1",12:"3,0,1 5,0,1",21:"2,0,1 4,0,1",22:"1,0,1 2,0,-1 3,0,1 6,0,1"})

def inv2(P,p):
 a,b,c,d=P; z=pow(a*d-b*c,-1,p)
 return (d*z,-b*z,-c*z,a*z)
def pos(a,b):return (a-1)*2+b-1
def isog(P,T,p):
 Q=inv2(P,p); V=inv2(T,p)
 for A,B,C in SS:
    a={};b={};c={}
    def plus(M,key,g):
      v=(M.get(key,0)+g)%p
      if v:M[key]=v
      else:M.pop(key,None)
    for (i,e),v in A.items():
        x,y=divmod(i,10)
        for k in (1,2):plus(a,(10*(x+6)+k,e),int(v)*Q[pos(k,y)])
    for (i,e),v in B.items():
        x,y=divmod(i,10)
        for u,w in product((1,2),repeat=2):plus(b,(10*u+w,e),int(v)*P[pos(x,u)]*T[pos(w,y)])
    for (i,e),v in C.items():
        x,y=divmod(i,10)
        for k in (1,2):plus(c,(10*(x+6)+k,e),int(v)*V[pos(y,k)])
    yield [a,b,c]

def unit(F,p):
 e=S.val(F);a=min(i for i,d in F if d==e)
 gain=F[a,e];s=pow(gain,-1,p)
 return e,gain,{(i,d-e):x*s%p for (i,d),x in F.items()}
def normalize(X,p):
 out=[]
 for A,B,C in X:
    e,v,Bn=unit(B,p)
    out.append([{(i,d+e):x*v%p for (i,d),x in A.items()},Bn,C])
 return out
def lead(F):
 e=S.val(F);return tuple(sorted((i,x) for (i,d),x in F.items() if d==e))
def paircand(X,p):
 v=[]
 for i in range(19):
    for j in range(19,len(X)):
        if lead(X[i][1])!=lead(X[j][1]):continue
        d=X[i][1].copy();S.add(d,X[j][1],-1,p)
        v.append((i,j,S.val(d)))
 return v
def flip(X,i,j,s,w,p):
 Y=[[F.copy() for F in t] for t in X]
 S.add(Y[i][0],Y[j][0],w,p,s)
 S.add(Y[j][2],Y[i][2],-w,p,s)
 return [t for t in Y if not S.dead(t)]
def candidate(P,T,X,p):
 Y=normalize(X+list(isog(P,T,p)),p)
 cand=paircand(Y,p)
 return sum(10+(4 if n==999 else 0) for i,j,n in cand),P,T,Y,cand

def run(p,n):
 X=[[C6.mod(F,p) for F in t] for t in C6.X19]
 gl=[t for t in product((-1,0,1),repeat=4) if abs(t[0]*t[3]-t[1]*t[2])==1 and next(x for x in t if x)!=-1]
 top=nlargest(n,(candidate(P,T,X,p) for P,T in product(gl,repeat=2)),key=lambda t:t[0])
 init=S.brent(normalize(X+list(isog((1,0,0,1),(1,0,0,1),p)),p),p)
 assert init=={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,9) for k,j in product((1,2),repeat=2)}
 tried=0
 for a,P,T,Y,cand in top:
    assert S.brent(Y,p)==init
    for i,j,prec in cand:
      for u,v in [(i,j),(j,i)]:
       for s in range(-2,3):
        if prec<999 and s+S.val(Y[v][0])+S.val(Y[u][2])+prec<=0:continue
        for w in (1,-1):
            Z=flip(Y,u,v,s,w,p); tried+=1
            if len(Z)<26:
                assert S.brent(Z,p)==init
                return dict(p=p,tried=tried,result=len(Z),P=P,T=T,u=u,v=v,s=s,w=w,move=[])
            for W,move in S.eliminations(Z,p,0):
                if len(W)<26:
                    assert S.brent(W,p)==init
                    return dict(p=p,tried=tried,result=len(W),P=P,T=T,u=u,v=v,s=s,w=w,move=move)
 return dict(p=p,tried=tried,top=len(top),result=26,best_scores=[ x[0] for x in top[:5] ])
if __name__=='__main__':
    print(json.dumps(run(int(sys.argv[1]),int(sys.argv[2]))),flush=True)
