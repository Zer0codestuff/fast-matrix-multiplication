#!/usr/bin/env python3
from collections import Counter
import json
def rank_word(M,n):
    rows=[(M>>(i*n))&((1<<n)-1) for i in range(n)]
    r=0
    for j in range(n):
        k=next((k for k in range(r,n) if rows[k]>>j&1),None)
        if k is None:continue
        rows[r],rows[k]=rows[k],rows[r]
        for k in range(r+1,n):
            if rows[k]>>j&1:rows[k]^=rows[r]
        r+=1
    return r
def polys(n):return range(1<<n,1<<(n+1))
def rem(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def types(n,last=1):
    if n==0:
        yield ();return
    for d in range(last.bit_length()-1 or 1,n+1):
        for f in polys(d):
            if rem(f,last):continue
            for b in types(n-d,f):yield (f,)+b
def op(typ,n):
    M=0;t=0
    for f in typ:
        d=f.bit_length()-1
        for j in range(d-1):M^=1<<((t+j+1)*n+t+j)
        for i in range(d):
            if f>>i&1:M^=1<<((t+i)*n+t+d-1)
        t+=d
    return M
tot=[]
for n in range(1,5):
    N=1<<(n*n);Id=sum(1<<(i*n+i) for i in range(n))
    rr=[rank_word(M,n) for M in range(N)]
    buckets=Counter();case=0;distance_evals=0
    gaps=[]
    for typ in types(n):
        M=op(typ,n)
        g=2*n-rr[M]-rr[M^Id]
        k=sum(rem(6,f)!=0 for f in typ)
        expected=n+max(k,(n-g+1)//2)
        actual=min(rr[C]+rr[Id^C]+rr[M^C] for C in range(N))
        assert actual==expected,(n,typ,actual,expected)
        distance_evals+=N;case+=1;buckets[str(actual)]+=1
    tot.append(dict(size=n,similarity_classes=case,median_candidates=distance_evals,ranks=buckets))
print(json.dumps(dict(status='PASS',exhaustive_binary_similarity_classes=tot),indent=2))
