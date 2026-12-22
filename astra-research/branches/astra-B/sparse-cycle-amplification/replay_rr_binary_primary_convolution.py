#!/usr/bin/env python3
"""Binary p-primary branch, independent exact group algebra checks."""
from random import Random
from itertools import product
from pathlib import Path
import json

def replay(D,b):
    R=Random(97214+D+23*b)
    N=1<<D; q=1<<b
    # Fixed 3×4 kernel, varying 4×5 data.
    k=[[R.randrange(q) for x in range(12)] for u in range(N)]
    f=[[R.randrange(q) for x in range(20)] for u in range(N)]
    def plus(u,v,sign=1):return [(x+sign*y)%q for x,y in zip(u,v)]
    def mm(A,B):return [sum(A[t*4+e]*B[e*5+i] for e in range(4))%q
                         for t,i in product(range(3),range(5))]
    def zeta(a,d,inverse=False,upper=False):
        a=[v[:] for v in a]
        for j in range(d):
            m=1<<j
            for u in range(1<<d):
                if u&m:
                    i,h=(u^m,u) if upper else (u,u^m)
                    a[i]=plus(a[i],a[h],-1 if inverse else 1)
        return a
    expect=[[0]*15 for _ in range(N)]
    for i,j in product(range(N),repeat=2):
        expect[i^j]=plus(expect[i^j],mm(k[i],f[j]))
    A,B=(zeta(P,D,upper=True) for P in (k,f))
    def trunc(K,F,d):
        a=[];b=[]
        for r in range(d+1):
            a.append(zeta([x if i.bit_count()==r else [0]*12 for i,x in enumerate(K)],d))
            b.append(zeta([x if i.bit_count()==r else [0]*20 for i,x in enumerate(F)],d))
        out=[[0]*15 for _ in K]
        for r in range(d+1):
            z=[[0]*15 for _ in K]
            for j in range(r+1):
                for i in range(len(K)):
                    z[i]=plus(z[i],mm(a[j][i],b[r-j][i]))
            z=zeta(z,d,inverse=True)
            for i,y in enumerate(z):
                if i.bit_count()==r:out[i]=y
        return out
    C=[[0]*15 for _ in range(N)]
    slices=0
    for J in range(N):
        s=J.bit_count()
        if s>=b:continue
        idx=[a for a in range(N) if not a&J]
        T=trunc([A[a|J] for a in idx],[B[a|J] for a in idx],D-s)
        for a,w in zip(idx,T):
            C[a|J]=plus(C[a|J],w,(-2)**s)
        slices+=1
    assert zeta(C,D,inverse=True,upper=True)==expect
    return dict(D=D,modulus=q,exact_output_coefficients=N*15,overflow_slices=slices)
out={"replays":[replay(D,b) for D,b in ((1,1),(3,2),(4,3),(3,5),(5,2),(0,1))]}
Path(__file__).with_name("RR-BINARY-PRIMARY-CONVOLUTION-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
