#!/usr/bin/env python3
from fractions import Fraction as F
from math import ceil
from itertools import product
import json
def m(A,B,C): return (A*B+C-1,A*C+B-1,B*C+A-1)
grid=[F(i,10) for i in range(11)]
fact=inter=0
for a,b,c in product(grid,repeat=3):
    left=c*(1-b)*(b*c*(1-a*c)-b*(1-a))+b*(1-c)*(b*c*(1-b+a*b)-a*c)
    right=b*c*(1-b)*(1-c)*(a*(c-b)+b-1)
    assert left==right
    if 0<b<1 and 0<c<1: assert right<0
    fact+=1
for beta,gamma in product(grid[1:-1],repeat=2):
    alpha=1-beta*gamma
    if min(m(beta,gamma,alpha))<0: continue
    assert beta>F(1,2) and gamma>F(1,2)
    assert 2*beta*gamma>max(beta,gamma)
    assert beta+(1-beta)==gamma+(1-gamma)==1
    inter+=1
def chart(n,A,B,C):
    u,v=A//n,B//n
    D=F(A*B,n*n)+C-n*n
    K=n*n
    for x,y in product({u,ceil(F(A,n))},{v,ceil(F(B,n))}):
        K=min(K,max(1,A-n*x,B-n*y,C-n*n+x*y))
    assert K<=max(1,n-1,D) and D<=K*3 # removing these three deficits gives a template
    if A%n==B%n==0: assert K==max(1,D)
    return K,D
cases=exact=0
for n in range(2,12):
    for A,B,C in product(range(1,n*n),repeat=3):
        # X attains the least cyclic margin iff C is a minimum density.
        if C>min(A,B) or A*B+(C-n*n)*n*n<=0: continue
        K,D=chart(n,A,B,C)
        cases+=1
        if K<=D: exact+=1
print(json.dumps({'identity_grid':fact,'interior_boundary_grid':inter,
                  'integer_charts':cases,'K_at_most_D':exact},indent=2,sort_keys=True))
