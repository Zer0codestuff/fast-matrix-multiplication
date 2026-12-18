"""Exact multi-step flip reachability of the 24-term abstract cyclic edge pair."""
from collections import Counter,defaultdict
from itertools import combinations
from functools import lru_cache as memo
from fractions import Fraction as F
import json,sys
from math import gcd,lcm
from pathlib import Path
from random import Random
from time import perf_counter
from edge_pair_abstract import abstract
HERE=Path(__file__).resolve().parent

@memo(240000)
def norm(v):
    den=lcm(*(x.denominator for x in v));n=[int(x*den) for x in v];g=gcd(*n)
    if not g:return tuple(n),F(0)
    if next(x for x in n if x)<0:g=-g
    return tuple(x//g for x in n),F(g,den)

@memo(420000)
def line(a,b,c):
    if c==a or c==b:return None
    j=next(i for i,x in enumerate(c) if x);v=None;k=c[j]
    for i,x in enumerate(c):
        q=a[i]*k-a[j]*x;r=b[i]*k-b[j]*x
        if not r:
            if q:return None
        elif v is None:v=F(-q,r)
        elif q+r*v:return None
    return v if v else None


def plus(U,V,a,b=F(1)):
    return tuple(a*x+b*y for x,y in zip(U,V))

def delta(U,V):
    out=defaultdict(F)
    for w,A,B,C in U:
        for i,j,k in ((i,j,k) for i,a in enumerate(A) if a for j,b in enumerate(B) if b for k,c in enumerate(C) if c):
            out[i,j,k]+=w*A[i]*B[j]*C[k]
    for w,A,B,C in V:
        for i,j,k in ((i,j,k) for i,a in enumerate(A) if a for j,b in enumerate(B) if b for k,c in enumerate(C) if c):
            out[i,j,k]-=w*A[i]*B[j]*C[k]
    return {k:v for k,v in out.items() if v}

def canonical(T):
    ans=[]
    for w,*Q in T:
        R=[norm(tuple(f)) for f in Q]
        for a,b in R:w*=b
        if w:ans.append((w,*(x for x,b in R)))
    return tuple(sorted(ans))

def merge(T):
    X=list(T)
    for j in range(1,4):
        k,l=(j%3)+1,((j+1)%3)+1;D={}
        for i,q in enumerate(X):
            t=q[k],q[l]
            if t not in D:D[t]=i;continue
            u=D[t];w,*a=X[u];x,*b=q;R=list(X[u]);R[0]=F(1);R[j]=plus(a[j-1],b[j-1],w,x)
            return canonical(X[:u]+[R]+X[u+1:i]+X[i+1:])
    return None

def exchanges(T,opened):
    P=[None]+[defaultdict(list) for _ in range(3)]
    for i,t in enumerate(T):
        for j in range(1,4):P[j][t[j]].append(i)
    for j in range(1,4):
        k,l=(j%3)+1,((j+1)%3)+1
        for dup in P[j].values():
            for i,h in combinations(dup,2):
                U,V=T[i],T[h]
                if U[k]==V[k] or U[l]==V[l]:continue
                for a,b in ((i,h),(h,i)):
                    X,Y=T[a],T[b];s=X[0]/Y[0]
                    K={p for z in P[k] if (p:=line(X[k],Y[k],z))}
                    K.update(-p/s for z in P[l] if (p:=line(Y[l],X[l],z)))
                    if opened:K.update(map(F,(-2,-1,F(-1,2),F(1,2),1,2)))
                    for p in K:
                        if abs(p.numerator)>50 or p.denominator>50:continue
                        P0,P1=list(X),list(Y);P0[k]=plus(X[k],Y[k],F(1),p);P1[l]=plus(Y[l],X[l],F(1),-s*p)
                        U0,U1=canonical((P0,P1))
                        if max(max(map(abs,t)) for x in (U0,U1) for t in x[1:])>1000:continue
                        yield tuple(sorted([q for i,q in enumerate(T) if i not in (a,b)]+[U0,U1]))

def score(T):
    p=[Counter(t[j] for t in T) for j in range(1,4)]
    deg=[sum(P[q]>1 for P,q in zip(p,t[1:])) for t in T];s=sorted(len(q) for q in p)
    return sum(v>=2 for v in deg)*5+3*sum(v==3 for v in deg)+sum(deg)-sum(s)

def run(width,depth,opened):
    rng=Random(688413);T=canonical((w,*V) for w,V in abstract());B=[T];seen=set(B);stamp=perf_counter();out=HERE/'d27-bulk-edges-open-exact-beam.json'
    for k in range(depth):
        D=[];m=0
        for S in B:
            for U in exchanges(S,opened):
                if U in seen:continue
                seen.add(U);m+=1
                V=merge(U)
                if V is not None:
                    assert not delta(T,V)
                    print('EXACT',len(V),'depth',k+1,'secs',round(perf_counter()-stamp,1),flush=True)
                    out.write_text(json.dumps(dict(depth=k+1,rank=len(V),terms=[[str(w),*X] for w,*X in V]),indent=2));return
                D.append((score(U),rng.random(),U))
        D.sort(reverse=True);B=[T for _,_,T in D[:width]]
        print('depth',k+1,'generated',m,'kept',len(B),'score',D[0][0] if D else None,'seen',len(seen),'sec',round(perf_counter()-stamp,1),flush=True)
        if not B:break
    out.write_text(json.dumps(dict(rank=None,depth=k+1,visited=len(seen),beam=width),indent=2))
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),len(sys.argv)>3 and sys.argv[3]=='open')
