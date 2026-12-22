#!/usr/bin/env python3
"""Characteristic-zero BWB + effective line filtrations. A positive row needs proof review."""
from functools import lru_cache
from itertools import combinations
from math import prod
from collections import Counter
import json

@lru_cache(None)
def h3(l,k):
    x=[k+3,2-l[2],1-l[1],-l[0]]
    out=[0]*4
    if len(set(x))==4:
        i=sum(x[a]<x[b] for a,b in combinations(range(4),2))
        y=sorted(x,reverse=True)
        nu=prod(y[a]-y[b] for a,b in combinations(range(4),2)); assert nu%12==0
        out[i]=nu//12
    return tuple(out)

@lru_cache(None)
def pieri(l,s):
    return [t for ix in combinations(range(3),s) if (t:=tuple(l[j]+(j in ix) for j in range(3)))[0]>=t[1]>=t[2]]

def prodh(l,k,s):
    return tuple(map(sum,zip(*(h3(t,k) for t in pieri(l,s)))))

@lru_cache(None)
def weights(l):
    # GL3 Gelfand-Tsetlin branching.
    out=Counter()
    for b0 in range(l[1],l[0]+1):
      for b1 in range(l[2],l[1]+1):
        for c0 in range(b1,b0+1):
            m=(c0,b0+b1-c0,sum(l)-b0-b1)
            u=m[0]-m[1]+m[2];v=-m[0]+m[1]+m[2];out[u,v]+=1
    return out

@lru_cache(None)
def line(a,b):
    if a==-1 or b==-1:return (0,0,0)
    out=[0]*3
    out[int(a<0)+int(b<0)]=abs((a+1)*(b+1))
    return tuple(out)
def ell(l,a,b):
    out=[0]*3
    for (u,v),m in weights(l).items():
        for i,x in enumerate(line(a+u,b+v)):out[i]+=m*x
    return out

def scout(n):
    hits=[];nex=0;worst={}
    for p in range(n+1):
      for q in range(p+1):
        l=(p,q,0)
        for k in range(-n-8,n+9):
          hp=h3(l,k); hq=prodh(l,k,1);hf=prodh(l,k,2)
          gl=[18*(max(0,hq[i]-hp[i]) + (max(0,hp[i+1]-hq[i+1]) if i<3 else 0)) for i in range(4)]
          if not any(gl):continue
          ez=ell(l,k,k-3)+[0]; ey=ell(l,k+3,k)+[0]
          gsup=[ey[i]+ez[i+1] if i<3 else 0 for i in range(4)]
          us=[4*hf[i]+6*hq[i]+min(2*hq[i]+ez[i],2*hf[i]+(gsup[i-1] if i else 0)) for i in range(4)]
          for i in range(4):
            if gl[i]:
                nex+=1; gap=us[i]-gl[i]
                if i not in worst or gap<worst[i][0]:worst[i]=[gap,l,k,gl[i],us[i]]
                if gap<0:hits.append([i,l,k,gl[i],us[i],list(hp),list(hq),list(hf),ez,ey])
    return {'max_partition':n,'cells_with_positive_generic_lower':nex,'closed_by_upper_lt_lower':len(hits),'best_by_degree':worst,'hits':hits[:100]}
if __name__=='__main__':print(json.dumps(scout(32),indent=2))
