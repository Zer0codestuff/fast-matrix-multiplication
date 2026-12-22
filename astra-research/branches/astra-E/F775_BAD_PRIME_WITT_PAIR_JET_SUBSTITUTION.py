#!/usr/bin/env python3
"""Treat p-valuations and digit jets as a second Laurent parameter, then re-fit a pair chart."""
from F772_bad_prime_fixed_pair_GRASSMANN_repair import *
import sys

def polydigits(x,p,H,balanced,stretch=1):
 m=vp(x,p);u=x/(Fraction(p)**m)
 d=u.numerator*pow(u.denominator,-1,p**(H+1))%p**(H+1)
 out={}
 for i in range(H+1):
    a=d%p
    if balanced and a>p//2:a-=p
    d=(d-a)//p
    if a:out[(m+i)*stretch]=a%p
 return out
def substitute(X,p,q,k,H,bal):
 Y=[]
 for t in X:
    row=[]
    for h,F in enumerate(t):
        if h==q:
            row.append({});continue
        g={}
        for (i,e),v in F.items():
            for d,c in polydigits(v,p,H,bal).items():
                key=(i,e+k*d);w=(g.get(key,0)+c)%p
                if w:g[key]=w
                else:g.pop(key,None)
        assert g
        row.append(g)
    Y.append(row)
 return Y
def verify_A(Y,A,p,q,sh,miss):
 out=[{} for _ in Y]
 for i,w in A:
    for (j,e),x in w.items():out[j][i,e]=x
 T=[t[:q]+[out[j]]+t[q+1:] for j,t in enumerate(Y) if out[j]]
 tar={tuple(t[:q]+[i]+t[q:])+(0,):1 for i,W in slices(q,sh,miss) for t in map(list,W)}
 assert R.S.brent(T,p)==tar
 return T
def run(p,X,sh,miss):
 best=999;bestcanon=None;num=0
 for q in range(3):
  target=slices(q,sh,miss)
  if p==5 and q==0:target=sorted(target,key=lambda t:t[0]%10!=3)
  for bal in (False,True):
   for H in range(0,7):
    for k in (1,2,3,4,5,7,9,12,16,24,32,-1,-2,-3):
     Y=substitute(X,p,q,k,H,bal)
     B,n=R.reducer(R.terms(Y,q,p),[],p)
     A=[(i,R.apply(B,w,p)) for i,w in target];bad=[i for i,w in A if w is None]
     num+=1
     if len(bad)<best:best=len(bad);bestcanon=(q,bal,H,k,bad,len(B),n)
     if not bad:
        T=verify_A(Y,A,p,q,sh,miss)
        return dict(p=p,shape=sh,result=len(T),tried=num,best=bestcanon,components=[[[i,e,v]for (i,e),v in f.items()]for t in T for f in t])
 return dict(p=p,shape=sh,result=None,tried=num,best=bestcanon)
if __name__=='__main__':
 for p in map(int,sys.argv[1:]):
    for X,sh,miss in [(X8,(3,2,2),32),(X11,(2,4,2),11)]:
        print(json.dumps(run(p,X,sh,miss)),flush=True)
