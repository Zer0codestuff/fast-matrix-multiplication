#!/usr/bin/env python3
"""All Laurent orders: retaining each p-normalized residue pair individually, test target."""
import F771_WIDTH8_GRASSMANN_LIMIT_REPAIR as R
import F764_width6_CORNER_AND_WIDTH8_CHAIN_SCOUT as C6
from F757_verify_width6_geometric_upper19 import *
from itertools import product
from collections import defaultdict
import json

def vp(x,p):
 c=0;n=x.numerator;d=x.denominator
 while n%p==0:c+=1;n//=p
 while d%p==0:c-=1;d//=p
 return c
def normalize(X,p):
 Y=[]
 for t in X:
  out=[]
  for A in t:
   m=min(vp(v,p) for v in A.values());B={}
   for k,v in A.items():
    w=v/(Fraction(p)**m)
    z=w.numerator*pow(w.denominator,-1,p)%p
    if z:B[k]=z
   assert B
   out.append(B)
  Y.append(out)
 return Y
def slices(q,shape,missing=None):
 m,n,p=shape;Z=defaultdict(dict)
 for i,k,j in product(range(1,m+1),range(1,n+1),range(1,p+1)):
    t=[10*i+k,10*k+j,10*i+j]
    if t[0]==missing:continue
    ij=tuple(t[z] for z in range(3) if z!=q)
    Z[t[q]][ij]=1
 return list(Z.items())
def solve(X,p,sh,miss=None):
 Y=normalize(X,p);report=[]
 for q in range(3):
    dst=slices(q,sh,miss); pair=R.terms(Y,q,p)
    B,n=R.reducer(pair,[],p)
    A=[(row,R.apply(B,v,p)) for row,v in dst]
    bad=[i for i,w in A if w is None]
    report.append([q,len(B),len(bad)])
    if not bad:
        new=[{} for _ in Y]
        for i,W in A:
            for (j,e),x in W.items():new[j][i,e]=x
        Z=[t[:q]+[new[j]]+t[q+1:] for j,t in enumerate(Y) if new[j]]
        m,n,p0=sh
        tar={(10*i+k,10*k+j,10*i+j,0):1 for i,k,j in product(range(1,m+1),range(1,n+1),range(1,p0+1)) if 10*i+k!=miss}
        assert R.S.brent(Z,p)==tar
        return dict(p=p,shape=sh,report=report,terms=len(Z),repair=str(A))
 return dict(p=p,shape=sh,report=report,terms=None)
if __name__=='__main__':
 for p in (2,3,5,7):
    for X,sh,miss in [(X8,(3,2,2),32),(X11,(2,4,2),11),(C6.X19,(6,2,2),None)]:
        print(json.dumps(solve(X,p,sh,miss)))
