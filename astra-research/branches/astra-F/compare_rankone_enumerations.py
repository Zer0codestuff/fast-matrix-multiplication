#!/usr/bin/env python3
"""Compare complete factor sets from column and transposed row enumeration."""
from lift_core import xor_words,bits
from sys import argv
from collections import Counter


def witnesses(path):
    out=set();ct=Counter();claimed={}
    for l in open(path):
        w=l.split();kind=w.pop(0)
        if kind=='count':
            i,s,h,f=map(int,w);claimed[i,s]=f;continue
        assert kind=='witness'
        i,s,a,b,k,*ns=map(int,w);assert len(ns)==k
        for j in range(1<<k):
            x=(i,s,a,b^xor_words(ns[t] for t in bits(j)))
            assert all(x[2:]) and x not in out
            ct[i,s]+=1;out.add(x)
    assert all(ct[t]==n for t,n in claimed.items())
    return out

if __name__=='__main__':
    family=argv[1] if len(argv)>1 else 'wide'
    S=witnesses(f'at47_rankone_rescue_{family}_results.txt')
    T={tuple(map(int,l.split())) for l in open(f'at47_rankone_transposed_{family}_results.txt')}
    assert T==S
    print(f'Complete compressed factor lists coincide after independent transpose / row equation elimination: {len(S)}')
