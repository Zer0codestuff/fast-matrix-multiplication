#!/usr/bin/env python3
"""Exact startup schedule and normalized effort checks."""
from fractions import Fraction as F
import json


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c


def powp(a,k):
    b=[1]
    for i in range(k):b=mul(b,a)
    return b


def main():
    # One unit below m: write m=u+1.
    a=mul(powp([3,2],4),powp(mul([2,3],[3,3]),3))
    b=mul(powp([1,2],4),powp(mul([4,3],[5,3]),3))
    diff=[x-y for x,y in zip(a,b)]
    while diff and diff[-1]==0:diff.pop()
    assert diff and all(x>0 for x in diff)
    N=32
    tab={(1,1):F(1)}
    P=[None,F(1)]
    for i in range(1,N):P.append(P[-1]*F((3*i+1)*(3*i+2),(3*i-1)*3*i))
    moves=0
    for x in range(1,N+1):
        for y in range(1,N+1):
            values=[]
            for t in range(1,x):
                A=2*(x-t)+y-1
                c=(A+t-1)//t
                prob=F(c+2,c)
                assert prob<=F(A+2*t,A)
                values.append(tab[x-t,y]*prob)
                moves+=1
            for t in range(1,y):
                A=x+2*(y-t)-1
                c=(A+t-1)//t
                prob=F(c+2,c)
                assert prob<=F(A+2*t,A)
                values.append(tab[x,y-t]*prob)
                moves+=1
            if values:tab[x,y]=max(values)
            u,v=sorted((x,y))
            assert tab[x,y]==P[u]*F(u+2*v-1,3*u-1)
            if (x,y)!=(1,1):
                assert F((x+y-1)**12,1)/tab[x,y]**9>=8
    print(json.dumps({'endpoint_exact_dp':len(tab),'legal_integer_jumps':moves,
                      'strict_polynomial_coefficients_low_to_high':diff},sort_keys=True))


if __name__=='__main__':main()
