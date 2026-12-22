#!/usr/bin/env python3
"""Primary BCLR border 5; exact rank-20 width-six tapes and cross-jet search in F2/F3."""
from F757_verify_width6_geometric_upper19 import *
import F763_integral_corner_LAURENT_JET_SCOUT as S
import F769_width8_cross_companion_LAURENT_flip_scout as FL
from itertools import product
from heapq import nlargest
import json,sys

# Landsberg–Ryder arXiv:1509.08323 §6 eq. (2), after shifting t^{-1}.
Y5=fromoutputs([
 "12,0,1", "12,0,-1 22,1,1", "21,0,1",
 "21,0,1 22,1,-1", "21,0,-1 12,0,-1"],
 ["22,0,1 21,0,1", "22,0,1", "21,0,1 12,1,1",
  "21,0,-1 11,1,1 12,1,-1","21,0,1"],
 {22:"1,-1,1 2,-1,1 3,-1,1 5,-1,1",
  11:"1,0,1 2,0,1",12:"2,0,-1",21:"3,-1,1 4,-1,1"})
# On inner slot swap both A and B in the second leaf, preserving A B.
def colswap(A):return {(10*(i//10)+3-i%10,e):v for (i,e),v in A.items()}
def rowswap(B):return {(10*(3-i//10)+i%10,e):v for (i,e),v in B.items()}
X10=Y5+[(rowmap(colswap(A),{1:1,2:3}),rowswap(B),rowmap(C,{1:1,2:3})) for A,B,C in Y5]

def isog(P,T,p):
 Q=FL.inv2(P,p); V=FL.inv2(T,p)
 for A,B,C in X10:
    a={};b={};c={}
    def plus(M,key,g):
      v=(M.get(key,0)+g)%p
      if v:M[key]=v
      else:M.pop(key,None)
    for (i,e),v in A.items():
        x,y=divmod(i,10)
        for k in (1,2):plus(a,(10*(x+3)+k,e),int(v)*Q[FL.pos(k,y)])
    for (i,e),v in B.items():
        x,y=divmod(i,10)
        for u,w in product((1,2),repeat=2):plus(b,(10*u+w,e),int(v)*P[FL.pos(x,u)]*T[FL.pos(w,y)])
    for (i,e),v in C.items():
        x,y=divmod(i,10)
        for k in (1,2):plus(c,(10*(x+3)+k,e),int(v)*V[FL.pos(y,k)])
    yield [a,b,c]

def candidate(P,T,X,p):
 Y=FL.normalize(X+list(isog(P,T,p)),p)
 cand=[]
 for i in range(10):
    for j in range(10,20):
        if FL.lead(Y[i][1])!=FL.lead(Y[j][1]):continue
        d=Y[i][1].copy();S.add(d,Y[j][1],-1,p)
        cand.append((i,j,S.val(d)))
 return sum(10+(4 if n==999 else 0) for i,j,n in cand),P,T,Y,cand

def run(p,n):
 X=[[S.mod(F,p) for F in t] for t in X10]
 gl=[t for t in product(range(p),repeat=4) if (t[0]*t[3]-t[1]*t[2])%p and next(x for x in t if x)==1]
 top=nlargest(n,(candidate(P,T,X,p) for P,T in product(gl,repeat=2)),key=lambda t:t[0])
 init={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,7) for k,j in product((1,2),repeat=2)}
 tried=0
 for a,P,T,Y,cand in top:
    assert S.brent(Y,p)==init
    for i,j,prec in cand:
      for u,v in [(i,j),(j,i)]:
       for s in range(-2,3):
        if prec<999 and s+S.val(Y[v][0])+S.val(Y[u][2])+prec<=0:continue
        for w in range(1,p):
            Z=FL.flip(Y,u,v,s,w,p); tried+=1
            if len(Z)<20:
                assert S.brent(Z,p)==init
                return dict(p=p,tried=tried,result=len(Z),P=P,T=T,u=u,v=v,s=s,w=w,move=[])
            for W,move in S.eliminations(Z,p,0):
                if len(W)<20:
                    assert S.brent(W,p)==init
                    return dict(p=p,tried=tried,result=len(W),P=P,T=T,u=u,v=v,s=s,w=w,move=move)
 return dict(p=p,tried=tried,top=len(top),result=20,best_scores=[x[0] for x in top[:5]])
if __name__=='__main__':
    verify(Y5,(2,2,2),11)
    verify(X10,(3,2,2))
    print(json.dumps(run(int(sys.argv[1]),int(sys.argv[2]))),flush=True)
