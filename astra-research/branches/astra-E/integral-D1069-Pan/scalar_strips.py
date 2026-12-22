#!/usr/bin/env python3
"""Certify removable t=0,1 and integral t=-1 scalar strips on projected D1069 charts."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-rectangular'))
from core import *
from math import comb
from functools import lru_cache

INF=100
def val2(a):return (abs(a)&-abs(a)).bit_length()-1 if a else INF
def order(e,V,a,t,bound=INF):
    # Evaluate only one incident variable. Other coefficients (and their unit
    # denominators) stay in an independent integer polynomial ring.
    J=defaultdict(int)
    if t==-1:
        for p,c in V:
            q=list(p);q[a]=0
            J[tuple(q)]+=c*(-1 if p[a]%2 else 1)
        return min((val2(x)-e[2*a+1]for x in J.values()if x),default=bound)
    for p,c in V:
        if t==0:J[tuple(p)]+=c
        else:
            for j in range(p[a]+1):
                q=list(p);q[a]=j
                J[tuple(q)]+=c*comb(p[a],j)
    return min((p[a]-e[2*a+t]for p,c in J.items()if c),default=bound)
def labelmin(V,a,leg,X,t):
    # a is either row vertex leg or col vertex (leg+1)%3.
    return min((order(*p,a,t)for i,p in enumerate(V)
           if (i//4 if a==leg else i%4) in X),default=INF)
def scan():
    R={}
    for a,t in itertools.product(range(3),(-1,0,1)):
        k=(a-1)%3;flags={}
        for i in range(4):
            bad=[]
            for h,z in enumerate(S0):
                p=labelmin(z[a],a,a,{i},t)
                q=labelmin(z[k],a,k,{i},t)
                if p+q<0:bad.append([h,p,q])
            flags[i]=bad
        print(a,t,[(i,len(p))for i,p in flags.items()],'intersection',
              sorted(set.intersection(*(set(z[0]for z in y)for y in flags.values()))),flush=True)
        R[a,t]=flags
    return R
if __name__=='__main__':
    a=scan()
    (H/'scalar-strips-generic.json').write_text(json.dumps({f'{j},{t}':r for (j,t),r in a.items()},indent=2)+'\n')
