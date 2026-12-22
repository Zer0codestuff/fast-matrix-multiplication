#!/usr/bin/env python3
from itertools import combinations
n=[0,0,0]
for E in combinations(range(6),4):
    a,b,c,d=E
    if a+d==b+c:
        n[0]+=1
    elif any(x+z==2*y for x,y,z in combinations(E,3) if x==a):
        n[1]+=1
    else:
        assert any(x+z==2*y for x,y,z in combinations(E,3))
        n[2]+=1
        print("strict shifted AP required:",E)
assert sum(n)==15
print("PASS grid/start-AP/strict-AP",n)
