#!/usr/bin/env python3
from itertools import combinations
import json
def red(e):
    v=[0]*(max(3,e+1));v[e]=1
    for j in range(len(v)-1,2,-1):
        v[j-2]-=v[j];v[j-3]-=v[j];v[j]=0
    return tuple(v[:3])
def plus(a,b,t=1):return tuple(x+t*y for x,y in zip(a,b))
def sign(i,j):return -1 if {i,j}=={0,2} else 1
def one(m):
    n=3*m;terms=[]
    for d in range(m):
        for i in range(3):
            a=tuple(int(j==3*d+i) for j in range(n));c=red(2*i)
            for k in range(3):
                if k!=i:c=plus(c,red(i+k),-sign(i,k))
            terms.append((a,a,c))
        for i,k in combinations(range(3),2):
            sg=sign(i,k)
            a=tuple(int(j==3*d+i)+sg*int(j==3*d+k) for j in range(n))
            terms.append((a,a,tuple(sg*z for z in red(i+k))))
    for i in range(n):
        for j in range(n):
            for k in range(3):
                want=red(i%3+j%3)[k] if i//3==j//3 else 0
                assert sum(a[i]*b[j]*c[k] for a,b,c in terms)==want
    return dict(lanes=m,length=len(terms),exact_coefficients=3*n*n,largest_factor=max(abs(t) for a,b,c in terms for v in (a,b,c) for t in v))
print(json.dumps(dict(status='PASS',fixtures=[one(m) for m in (1,2,3,4,5)]),indent=2))
