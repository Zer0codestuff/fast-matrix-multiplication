#!/usr/bin/env python3
from itertools import combinations, permutations
from math import comb
import json
def parts(n,h=None):
    if n==0:
        yield ()
    else:
        for i in range(1,min(n,h or n)+1):
            for q in parts(n-i,i):yield (i,)+q
def det(M):
    r=len(M)
    return sum((-1)**sum(s[i]>s[j] for i,j in combinations(range(r),2))*__import__('math').prod(M[i][s[i]]for i in range(r))for s in permutations(range(r)))
def curve(part,p):
    E={(a,b)for b,ln in enumerate(part) for a in range(ln)}
    idx={}
    for n in range(sum(part)):
        R=sorted(b for a,b in E if a+b==n)
        if not R:continue
        poss=[]
        for C in combinations(range(n+1),len(R)):
            M=[[comb(n-j,b-j)*(-1)**j if b>=j else 0 for j in C]for b in R]
            D=det(M)
            if (D%p if p else D):poss.append((sum(R)+sum(C),C,D))
        idx[n]=min(poss)
    return sum(part)-sum(x[0]for x in idx.values()),idx
D={str(p):{str(d):[{'rows':q,'chi':curve(q,p)[0],'D':curve(q,p)[1]} for q in parts(d)]for d in (4,5)}for p in (0,2,3,5,7)}
print(json.dumps(D,indent=2))
