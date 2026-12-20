#!/usr/bin/env python3
"""Replay source factors, packet partition, and rigorous arithmetic intervals."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
import hashlib,json,sys
from itertools import product
from math import gcd
from pathlib import Path
src=Path(__file__).resolve().parent.parent/'ultra-five-square-lifting'/'integral-lita'
sys.path.insert(0,str(src))
from lita_fork_drift import cert

def mul(x,y,k):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c+k*b*d)

def normalize(F,k):
    for j,(a,b) in F:
        d=a*a+k*a*b+b*b
        if d in (-1,1):
            t=(d*(a+k*b),-d*b)
            V=tuple((j,mul(x,t,k))for j,x in F)
            assert all(mul((a,b),v,k)==x for (_,v),(_,x)in zip(V,F))
            return V
    d=gcd(*(a for _,x in F for a in x))
    s=1 if F[0][1] > (0,0) else -1
    V=tuple((j,(a//(s*d),b//(s*d)))for j,(a,b)in F)
    assert all(mul((s*d,0),v,k)==x for (_,v),(_,x)in zip(V,F))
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
