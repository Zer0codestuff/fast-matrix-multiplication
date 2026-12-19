#!/usr/bin/env python3
"""Check exact two-source/two-target convex tests versus rational transport."""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from collections import defaultdict,Counter
import json


def slopes(P):return [(F(b,c),a*c)for a,b,c in P]


def curve(S,T):
    A=slopes(S);B=slopes(T)
    points=sorted(set(x for x,m in A+B))
    f=lambda data,z:sum(w*min(x,z)for x,w in data)
    return [(z,f(A,z)-f(B,z))for z in points]


def coupling22(S,T):
    # The first column/first source flow t determines the other three.
    (a,m),(b,n)=slopes(S);(x,r),(y,s)=slopes(T)
    assert m+n==r+s and a*m+b*n==x*r+y*s
    if x==y:
        return None if a!=x or b!=x else [[F(m*r,m+n),F(m*s,m+n)],[F(n*r,m+n),F(n*s,m+n)]]
    t=m*(a-y)/(x-y)
    M=[[t,m-t],[r-t,n-r+t]]
    if any(v<0 for row in M for v in row):return None
    assert sum(v*w for v,w in zip(M[1],(x,y)))==n*b
    return M


def run():
    groups=defaultdict(list)
    for P in combinations_with_replacement(product(range(1,4),range(1,5),range(1,5)),2):
        groups[sum(a*b for a,b,c in P),sum(a*c for a,b,c in P)].append(P)
    yes=no=0
    for packets in groups.values():
        for S in packets:
            for T in packets:
                K=coupling22(S,T)
                pred=all(delta>=0 for z,delta in curve(S,T))
                assert (K is not None)==pred
                if pred:
                    E=[[p/(S[i][0]*T[j][2])for j,p in enumerate(row)]for i,row in enumerate(K)]
                    assert all(sum(x*T[j][1] for j,x in enumerate(row))==S[i][1] and
                               sum(x*T[j][2] for j,x in enumerate(row))==S[i][2]
                               for i,row in enumerate(E))
                    assert all(sum(S[i][0]*E[i][j]for i in range(2))==T[j][0]for j in range(2))
                    yes+=1
                else:no+=1
    S=[(4,7,7)];T=[(2,2,12),(2,12,2)]
    assert all(delta>=0 for z,delta in curve(S,T))
    return dict(exhaustive_two_by_two_pairs=yes+no,rational_transport=yes,fractional_impossible=no,
          strict_example=dict(source=S,target=T,
              slice_tests=[[str(z),str(d)]for z,d in curve(S,T)],
              necessary_integer_exponents=["1/2","1/2"],least_refinement=2))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
