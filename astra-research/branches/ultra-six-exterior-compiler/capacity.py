#!/usr/bin/env python3
"""Exhaust the six-class exterior capacity test and replay the square closed form."""
from itertools import product
import json

def enum(core,reserve,weights=(1,1,1)):
    E=[(h,i,j)for h in range(3)for i,j in product((0,1),repeat=2)if i or j]
    M=[core,reserve]
    best=-1;support=[]
    for z in range(1<<len(E)):
        F={e for j,e in enumerate(E)if z>>j&1}|{(h,0,0)for h in range(3)}
        if any((i or j or k)and M[i][0] and M[j][1]and M[k][2] and
               (0,i,j)in F and (1,j,k)in F and (2,k,i)in F for i,j,k in product((0,1),repeat=3)):continue
        L=[sum(M[i][h]*M[j][(h+1)%3]for g,i,j in E if g==h and (h,i,j)in F)for h in range(3)]
        value=sum(w*x for w,x in zip(weights,L))
        if value>best:best=value;support=[L]
        elif value==best and L not in support:support.append(L)
    return best,support
def closed(n,a,b,c):return n*(a+b+c)+a*b+b*c+c*a-min(a*b,b*c,c*a)
if __name__=='__main__':
    tests=0
    for n in range(1,6):
        for a,b,c in product(range(5),repeat=3):
            T,_=enum((n,)*3,(a,b,c));assert T==closed(n,a,b,c)
            tests+=1
    print(json.dumps(dict(square_profiles=tests,rectangular_samples=[
        dict(core=K,reserve=E,weights=W,optimum=enum(K,E,W))
        for K,E,W in (((5,6,7),(1,3,2),(1,1,1)),((5,6,7),(2,3,6),(2,1,3)))]),sort_keys=True))
