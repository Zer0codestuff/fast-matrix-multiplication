#!/usr/bin/env python3
"""Diagonal physical valuations on fixed PAIR legs only; reconstruct the third from saturated limit."""
from F772_bad_prime_fixed_pair_GRASSMANN_repair import *
import random,sys,ast
from itertools import combinations

def annotated(X,p,q):
 axes=[i for i in range(3) if i!=q]
 return [[[(i,e,(l:=vp(v,p)), (w:=v/Fraction(p)**l).numerator*pow(w.denominator,-1,p)%p) for (i,e),v in t[h].items()] for h in axes] for t in X]
def gauge(ann,p,z,sh,q):
 m,n,o=sh; a=m-1;b=n-1;c=o-1
 u=(0,)+z[:a];v=(0,)+z[a:a+b];w=(0,)+z[a+b:a+b+c];s=z[-1]
 axes=[i for i in range(3) if i!=q]
 out=[]
 for row in ann:
    F={}
    for h,t in zip(axes,row):
        D=[];lo=10000
        for i,e,pr,unit in t:
            x,y=divmod(i,10);x-=1;y-=1
            g=(u[x]+v[y] if h==0 else (-v[x]+w[y] if h==1 else (-u[x]-w[y])))+s*e
            d=g+pr;D.append((i,e,d,unit));lo=min(lo,d)
        F[h]={(i,e):un for i,e,d,un in D if d==lo}
    out.append([F.get(j,{}) for j in range(3)])
 return out
def attempt(Y,p,q,sh,miss):
 C=R.terms(Y,q,p);B,n=R.reducer(C,[],p)
 M=[]
 for i,s in slices(q,sh,miss):
    z=R.apply(B,s,p)
    if z is None:return None
    M.append((i,z))
 new=[{} for _ in Y]
 for i,W in M:
    for (j,e),x in W.items():new[j][i,e]=x
 T=[t[:q]+[new[j]]+t[q+1:] for j,t in enumerate(Y) if new[j]]
 tar={tuple(t[:q]+[i]+t[q:])+(0,):1 for i,W in slices(q,sh,miss) for t in map(list,W)}
 assert R.S.brent(T,p)==tar
 return T,M
def run(p,q,many,mode):
 if mode=='old11':X=X11;sh=(2,4,2);miss=11
 elif mode=='old8':X=X8;sh=(3,2,2);miss=32
 else:X=C6.X19;sh=(6,2,2);miss=None
 ann=annotated(X,p,q);dim=sum(sh)-2
 r=random.Random(310)
 def options():
    base=(0,)*dim; yield base
    for a in range(dim):
        for v in range(-4,5):
            if v:yield base[:a]+(v,)+base[a+1:]
    if dim<=10:
        for i,j in combinations(range(dim),2):
            for x,y in product((-3,-2,-1,1,2,3),repeat=2):
                z=list(base);z[i]=x;z[j]=y;yield tuple(z)
    if dim<=6:
        yield from product(range(-2,3),repeat=dim)
    for i in range(many):
        yield tuple(r.randint(-3,3) for j in range(dim))
 seen=set(); tried=0
 for z in options():
    Y=gauge(ann,p,z,sh,q)
    key=tuple(tuple(tuple(sorted(f)) for f in t) for t in Y)
    if key in seen:continue
    seen.add(key);tried+=1
    z_out=attempt(Y,p,q,sh,miss)
    if z_out:
        T,M=z_out
        return dict(p=p,q=q,dim=dim,tried=tried,result=len(T),valuation=z,terms=[[[i,e,v] for (i,e),v in f.items()] for t in T for f in t])
 return dict(p=p,q=q,dim=dim,tried=tried,result=None)
if __name__=='__main__':print(json.dumps(run(*map(int,sys.argv[1:4]),sys.argv[4])),flush=True)
