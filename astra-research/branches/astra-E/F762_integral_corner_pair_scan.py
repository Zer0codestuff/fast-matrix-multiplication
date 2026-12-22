#!/usr/bin/env python3
from F761_integral_corner_scout import X13
from F753_verify_relation_span_companions import rank as old_rank
from itertools import product
from collections import defaultdict

def eval_F(f,p,x):
 d=defaultdict(int)
 for (i,e),v in f.items():d[i]=(d[i]+pow(x,e,p)*int(v))%p
 return d
def mr(X,p,x,n):
 use=[j for j in range(3) if j!=n];cols=[]
 for t in X:
  a,b=[eval_F(t[j],p,x) for j in use]
  cols.append({(i,j):(v*w)%p for (i,v),(j,w) in product(a.items(),b.items()) if v*w%p})
 d=sorted(set().union(*(set(c) for c in cols)))
 return old_rank([[c.get(y,0) for c in cols] for y in d],p)
def masked(X,q,key):
 for t in X:
  u=list(t);u[q]={(i,e):v for (i,e),v in u[q].items() if i!=key}
  if u[q] and sum(min(e for i,e in F) for F in u)<=0:yield u
def scout():
 for p in (2,3,5,7,101,103):
  for q in (0,2):
   for j in sorted({i for t in X13 for i,e in t[q]}):
    X=list(masked(X13,q,j))
    w=[max(mr(X,p,x,h) for x in range(1,min(p,7))) for h in range(3)]
    if min(w)<len(X):print(p,q,j,len(X),w)
if __name__=='__main__':scout()
