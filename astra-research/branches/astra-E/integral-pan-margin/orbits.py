#!/usr/bin/env python3
"""Finite coefficient-count certificate for one-sided sparse ghost Pan."""
from margin import Tape
from itertools import product, permutations
from collections import Counter
import json,sys,math

def orbit(f,H=4):
    T=Tape(H,[[int(f[2*i+b])for b in range(2)]for i in range(3)])
    out={}
    for name,p in [('symmetric',3),('repeated',2),('pure',1),('mixed',3),
                   ('pure_margin',1),('margin',2)]:
        Q=Counter()
        for tags in product(product(range(2),range(p+1)),repeat=p):
            fixed=[]
            for b,i in tags:
                if i and i not in fixed:
                    if i!=len(fixed)+1:break
                    fixed.append(i)
            else:
                q=tuple(i+(H+1)*b for b,i in tags)
                if name in ('symmetric','repeated')and len(set(q))!=p:continue
                Q[len(fixed)]+=sum(T.cost(getattr(T,name)(c,*q)) for c in range(1 if name=='margin' else 2))
        out[name]=(2 if name=='repeated' else (3 if name=='symmetric' else 1),[Q[i]for i in range(4)])
    out['sym_anchor']=(1,[sum(T.cost(T.sym_anchor(bit))for bit in range(2)),0,0,0])
    T.x.cache_clear();T.y.cache_clear()
    return out,T.n

def fval(O,n):
    V=[math.prod(n-i for i in range(k))for k in range(4)]
    d=0
    for div,s in O.values():
        u=sum(a*b for a,b in zip(s,V))
        assert u%div==0
        d+=u//div
    return d

if __name__=='__main__':
    A=[''.join(map(str,f))for f in product(range(2),repeat=6)]
    Q={}
    for f in A:
        O,dim=orbit(f)
        assert fval(O,4)==Tape(4,[[int(f[2*i+b])for b in range(2)]for i in range(3)]).counts()['total']
        Q[f]=dict(orbits=O,profile=[n-16 for n in dim],test4=fval(O,4),h14=fval(O,14))
    print(json.dumps(Q,indent=2,sort_keys=True))
