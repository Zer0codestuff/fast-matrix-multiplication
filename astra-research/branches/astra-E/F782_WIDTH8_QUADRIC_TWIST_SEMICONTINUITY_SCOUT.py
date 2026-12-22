#!/usr/bin/env python3
"""Bidegree tests on D (not just P³ twists) of the pure (4,4)+points t8 profile."""
from itertools import product
from functools import lru_cache
import sys,json

def mono(d):
 if d==-1:return None
 return int(d<0),list(range(d+1 if d>=0 else -d-1))
def line(u,v):
 s,t=mono(u),mono(v)
 if s is None or t is None:return -1,[]
 return s[0]+t[0],list(product(s[1],t[1]))
def hline(u,v):
 a=[0]*3
 q,v=line(u,v)
 if q>=0:a[q]=len(v)
 return a
def step(d,i,k):
 if d>=0:return i+k
 if d<=-3:
    v=i-k
    return v if 0<=v<=-d-3 else None
 return None
def rank(cols,p):
 B={}
 for col in cols:
    c={k:v%p for k,v in col.items() if v%p}
    while c:
      i=min(c);a=c[i]
      if i not in B:
        ai=pow(a,-1,p);B[i]={j:b*ai%p for j,b in c.items()};break
      for j,b in B[i].items():
        v=(c.get(j,0)-a*b)%p
        if v:c[j]=v
        else:c.pop(j,None)
 return len(B)

@lru_cache(None)
def specs(n):
 t=[[(0,1,1)],[(1,0,1)],[(0,0,1),(1,1,-1)]]
 return t if n==3 else [[(a,b,1)] for a,b in product((0,1),repeat=2)]
@lru_cache(None)
def hs(u,v,n,p,dual):
 # Direct: 0 -> O(u−1,v−1) -> O(u,v)^n -> Q_n(u,v) -> 0.
 # Dual:   0 -> Q_n*(u,v) -> O(u,v)^n -> O(u+1,v+1) -> 0.
 if not dual:a,b=u-1,v-1;mults=(1,n)
 else:a,b=u,v;mults=(n,1)
 i,L=line(a,b);j,M=line(a+1,b+1)
 rk=[0]*3
 if i==j and i>=0:
    cols=[]
    for h in range(mults[0]):
      for x,y in L:
        d={}
        for g in range(mults[1]):
            fk=specs(n)[g if not dual else h]
            for k,l,s in fk:
              X=step(a,x,k);Y=step(b,y,l)
              if X is not None and Y is not None:d[g,X,Y]=s
        cols.append(d)
    rk[i]=rank(cols,p)
 hB=[mults[0]*h for h in hline(a,b)];hA=[mults[1]*h for h in hline(a+1,b+1)]
 if not dual:return [hA[k]-rk[k]+(hB[k+1]-rk[k+1] if k<2 else 0)for k in range(3)]
 return [hB[k]-rk[k]+(hA[k-1]-rk[k-1] if k else 0)for k in range(3)]

def scout(p,n):
 maxbad=[None]*5;hits=[]
 for u,v in product(range(-n,n+1),repeat=2):
    gn=[24*a for a in hs(u,v,3,p,False)]
    q=hs(u,v,4,p,False);f=hs(u+1,v+1,4,p,True)
    sh=[8*q[i]+6*f[i]for i in range(3)]
    for ell in range(5): # ell on major, 4−ell on other slots
        a=hline(u-3,v-6);b=hline(u-1,v-4)
        # Exact Euler, upper line+puntual long exact without knowing evaluation ranks.
        A=[a[0],a[1]+ell,a[2]];B=[b[0],b[1]+ell,b[2]]
        hi=[sh[i]+2*q[i]+B[i]+(A[i+1] if i<2 else 0)+(4-ell if i<2 else 0) for i in range(3)]
        gap=[hi[i]-gn[i]for i in range(3)]
        if min(gap)<0:hits.append([ell,u,v,gn,hi,gap])
        z=[min(gap),u,v,gn,hi,gap]
        if maxbad[ell] is None or z[0]<maxbad[ell][0]:maxbad[ell]=z
 return dict(p=p,window=n,tested=5*(2*n+1)**2,best=maxbad,hits=hits[:100],hit_count=len(hits))
if __name__=='__main__':print(json.dumps(scout(int(sys.argv[1]),int(sys.argv[2]))))
