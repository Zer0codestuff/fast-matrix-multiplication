#!/usr/bin/env python3
"""Targeted restoration only of B row-3 entries (and the missing B22 of term 3) in the p5 pair chart."""
from F772_bad_prime_fixed_pair_GRASSMANN_repair import *
from random import Random
import sys
p=5;Y=normalize(X11,p)
lost=[(i,k) for i,t in enumerate(X11) for k,v in t[1].items() if vp(v,p)>0]
row32=[key for key in lost if key[1][0]==32]
row31=[key for key in lost if key[1][0]==31]
unitdata={}
for i,k in lost:
    u=X11[i][1][k]/(Fraction(p)**vp(X11[i][1][k],p))
    unitdata[i,k]=u.numerator*pow(u.denominator,-1,p)%p
zz=slices(0,(2,4,2),11)
# Check third-inner-index slices first.
zz=sorted(zz,key=lambda t:t[0]%10!=3)
def attempt(z):
 T=[t.copy() for t in Y]
 for (i,k),v in z.items():
    T[i][1]=T[i][1].copy()
    if v:T[i][1][k]=v
    else:T[i][1].pop(k,None)
 B,h=R.reducer(R.terms(T,0,p),[],p)
 W=[]
 for i,s in zz:
    a=R.apply(B,s,p)
    if a is None:return
    W.append((i,a))
 A=[{} for _ in T]
 for i,w in W:
    for (j,e),x in w.items():A[j][i,e]=x
 T=[[A[j],t[1],t[2]] for j,t in enumerate(T) if A[j]]
 tar={(i,j,k,0):1 for i,w in zz for j,k in w}
 assert R.S.brent(T,p)==tar
 return T
def candidates(n):
 yield unitdata
 for z in product(range(p),repeat=len(row32)):
    w=dict(zip(row32,z));yield w;yield {**unitdata,**w}
 r=Random(76)
 for _ in range(n):
    yield {x:r.randrange(p) for x in lost}
if __name__=='__main__':
    for tried,z in enumerate(candidates(int(sys.argv[1])),1):
      a=attempt(z)
      if a:
        print(json.dumps(dict(tried=tried,result=len(a),z=str(z),components=[[[i,e,v]for (i,e),v in f.items()]for t in a for f in t])))
        break
    else:print(json.dumps(dict(tried=tried,result=None,lost=str(lost))))
