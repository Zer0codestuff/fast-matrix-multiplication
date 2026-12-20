#!/usr/bin/env python3
"""Replay source factors, packet partition, and rigorous arithmetic intervals."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
import hashlib,json,sys
from itertools import product
from math import gcd
from pathlib import Path
from functools import lru_cache
import gzip
def ring_mul(x,y,k):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c+k*b*d)

def normalize(F,k):
    for j,(a,b) in F:
        d=a*a+k*a*b+b*b
        if d in (-1,1):
            t=(d*(a+k*b),-d*b)
            V=tuple((j,ring_mul(x,t,k))for j,x in F)
            assert all(ring_mul((a,b),v,k)==x for (_,v),(_,x)in zip(V,F))
            return V
    d=gcd(*(a for _,x in F for a in x))
    s=1 if F[0][1] > (0,0) else -1
    V=tuple((j,(a//(s*d),b//(s*d)))for j,(a,b)in F)
    assert all(ring_mul((s*d,0),v,k)==x for (_,v),(_,x)in zip(V,F))
    return V

def load(p):
    with p.open() as f:
        n,r,k=map(int,next(f).split())
        T=[]
        for l in f:
            a=list(map(int,l.split()));i=2;U=[]
            for _ in range(3):
                L=a[i];i+=1
                U.append(normalize(tuple((a[j],(a[j+1],a[j+2]))for j in range(i,i+3*L,3)),k));i+=3*L
            assert i==len(a);T.append(tuple(U))
        assert len(T)==r
        return n,k,T

scale=10**24
ZERO=(Q(0),Q(0))
ONE=(Q(1),Q(1))
def I(x):return (Q(x),Q(x))
def floor(x):return x.numerator//x.denominator
def out(a):return Q(floor(a[0]*scale),scale),Q(-floor(-a[1]*scale),scale)
def add(a,b):return out((a[0]+b[0],a[1]+b[1]))
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    v=[x*y for x in a for y in b];return out((min(v),max(v)))
def inv(a):
    assert a[0]>0
    return out((1/a[1],1/a[0]))
def isum(a):
    z=ZERO
    for v in a:z=add(z,v)
    return z

def log_between_1_2(x):
    z=(x-1)/(x+1);assert 0<=z<=Q(1,3)
    k=40
    a=2*sum(z**(2*j+1)/(2*j+1)for j in range(k))
    return out((a,a+2*z**(2*k+1)/((2*k+1)*(1-z*z))))
@lru_cache(None)
def log_bounds(x):
    assert x>=1
    e=x.bit_length()-1
    return add(mul(I(e),log_between_1_2(Q(2))),log_between_1_2(Q(x,1<<e)))

def exp_positive(x):
    assert 0<=x<20
    A=Q(1);v=Q(1);k=96
    for j in range(1,k+1):
        v*=x/j;A+=v
    return out((A,A+(v*x/(k+1))/(1-x/(k+2))))
def exp_point(x):
    return exp_positive(x) if x>=0 else inv(exp_positive(-x))
def exp_bounds(x):return out((exp_point(x[0])[0],exp_point(x[1])[1]))
@lru_cache(None)
def pow_bounds(x,e):return exp_bounds(mul(log_bounds(x),e))

def cert(n,R,C,E,eps,kappa):
    U=R-sum(w*c for V in C for w,c in V.items())
    T=(E[0]/3,E[1]/3)
    assert Q(2,3)<T[0]-eps and 2*(1-T[0]+eps)<kappa
    def profile(t):
        return add(I(U),isum(mul(I(c),pow_bounds(w,t))for V in C for w,c in V.items()))
    signs=[sub(profile(I(x/3)),pow_bounds(n,I(x)))for x in E]
    assert signs[0][0]>0 and signs[1][1]<0,signs
    B=(T[0]-eps,T[1]-eps)
    P0=inv(pow_bounds(n,mul(I(3),B)))
    W=mul(P0,profile(B))
    assert W[0]>1
    def X(i,sign):
        return mul(P0,isum(mul(mul(I(c),pow_bounds(w,B)),sub(pow_bounds(w,I(sign*kappa)),ONE))
                          for w,c in C[i].items()))
    def rate(i,j):return add(sub(W,ONE),add(X(i,1),X(j,-1)))
    A,B0,C0=rate(1,0),rate(2,1),rate(2,0)
    margin=-(C0[1]+max(0,A[1],B0[1]))
    assert margin>0,(A,B0,C0)
    return dict(root_signs=[[str(x)for x in F]for F in signs],
     tilt_range=[str(x)for x in W],forward_drifts=[[str(x)for x in F]for F in (A,B0,C0)],strict_drift_margin=str(margin))


def main():
    a=ArgumentParser();a.add_argument("names",type=Path,nargs='+');o=a.parse_args()
    br={30:("2.75886929","2.75886931"),32:("2.75855254","2.75855257"),34:("2.75852876","2.75852878"),36:("2.75869714","2.75869717")}
    for p in o.names:
        D=json.loads(p.read_bytes());f=p.parent/D['file'];n,k,T=load(f);R=len(T)
        assert hashlib.sha256(f.read_bytes()).hexdigest()==D["source_sha256"]
        assert (n,R)==(D['n'],D['R']) and k==3-n//2
        C=[Counter()for _ in range(3)];U=set()
        for i,J in D['tape']:
            assert 0<=i<3 and 1<len(J)<n
            assert len(set(J))==len(J) and all(0<=j<R and j not in U for j in J)
            assert len({T[j][i]for j in J})==1
            C[i][len(J)]+=1;U.update(J)
        assert [{str(k):v for k,v in c.items()} for c in C]==D['packs']
        e=tuple(map(Q,br[n]));eps=Q("0.00000001");kap=Q("0.161")
        Z=cert(n,R,C,e,eps,kap)
        print(json.dumps(dict(n=n,R=R,source=f.name,pack_counts=[dict(c)for c in C],singletons=R-len(U),e=list(br[n]),eps=str(eps),kappa=str(kap),**Z),sort_keys=True),flush=True)
if __name__=="__main__":main()
