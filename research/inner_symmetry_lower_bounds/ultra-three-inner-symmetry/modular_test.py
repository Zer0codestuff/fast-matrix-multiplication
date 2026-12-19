#!/usr/bin/env python3
"""Independent finite tests for the modular rank inequality in README.md; no third-party packages."""
from itertools import product
import json

def rem(x,f):
    while x.bit_length()>=f.bit_length():
        x^=f<<(x.bit_length()-f.bit_length())
    return x
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1;y>>=1
    return z
def rank2(columns):
    piv={}
    for x in columns:
        while x:
            t=x.bit_length()-1
            if t not in piv:piv[t]=x;break
            x^=piv[t]
    return len(piv)
def reshapes(m,fs,rows):
    mod=(1<<m)|1
    assert len(rows)==4
    a,b,c,d=rows
    cols=([rem(a<<j,mod)|(rem(c<<j,mod)<<m) for j in range(m)]+
          [rem(b<<j,mod)|(rem(d<<j,mod)<<m) for j in range(m)])
    rank=rank2(cols)
    low=0
    for f,e in fs:
        u,v,w,t=[rem(x,f) for x in rows]
        rf=2 if rem(mul(u,t)^mul(v,w),f) else int(any((u,v,w,t)))
        low+=(f.bit_length()-1)*e*rf
    assert low<=rank
    return rank-low
def instances(n):
    if n<=4:
        yield from product(range(1<<n),repeat=4);return
    # Fixed xorshift64* for repeatability; include structured singular matrices.
    mask=(1<<64)-1;s=0x9e3779b97f4a7c15
    for h in range(16384):
        q=[]
        for _ in range(4):
            s^=s>>12;s^=(s<<25)&mask;s^=s>>27
            q.append(((s*2685821657736338717)&mask)>>(64-n))
        a,b,c,d=q
        yield (a,b,a,b) if h%4==0 else (a,b,c,d)
def main():
    out=[]
    for n,fs in [(2,[(3,2)]),(3,[(3,1),(7,1)]),(4,[(3,4)]),(6,[(3,2),(7,2)])]:
        f=1
        for v,e in fs:
            for _ in range(e):f=mul(f,v)
        assert f==(1<<n)|1
        counts={}
        for q in instances(n):
            gap=reshapes(n,fs,q);counts[gap]=counts.get(gap,0)+1
        out.append({"n":n,"field":"F2","exhaustive":n<=4,"tested":sum(counts.values()),"gap_histogram":counts})
    print(json.dumps(out,indent=2))
if __name__=="__main__":main()
