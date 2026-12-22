#!/usr/bin/env python3
from masked_triangle import *
from fractions import Fraction
from itertools import product

def rank(cols):
    piv={}
    for col in cols:
        col={i:Fraction(v) for i,v in col.items() if v}
        while col:
            p=min(col);s=col[p]
            if p not in piv:
                piv[p]={i:v/s for i,v in col.items()}
                break
            for i,v in piv[p].items():
                w=col.get(i,0)-s*v
                if w:col[i]=w
                else:col.pop(i,None)
    return len(piv)

def full(T,Ax):
    for F in T:
        for a in range(3):
            b,c=(a+1)%3,(a+2)%3
            p=next(i for i,v in enumerate(F[a])if v)
            for i in Ax:
                if a<2 and i==p:continue
                V={}
                for j,k in product(Ax,repeat=2):
                    if len({E[i],E[j],E[k]})!=3:continue
                    Z=[0,0,0];Z[a]=i;Z[b]=j;Z[c]=k
                    f=F[b][j]*F[c][k]
                    if f:V[tuple(Z)]=f
                yield V

for p in range(2):
    Q=list(full([T[i] for i in M[p]],O[p]))
    print(json.dumps(dict(orientation=p,variables=len(Q),rank_Q=rank(Q))))
