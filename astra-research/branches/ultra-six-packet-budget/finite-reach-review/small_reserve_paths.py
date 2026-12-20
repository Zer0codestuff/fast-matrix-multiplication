#!/usr/bin/env python3
"""Exact bounded-coefficient hidden reserves and nonincreasing split simulations."""
from itertools import product,combinations
import json
from math import gcd

ZPATHS=(((0,1,-1),(0,1,-1),(1,0,1),(0,1,-1),(0,2,1),(2,1,1)),((0,1,-1),(2,0,-1),(2,1,1),(0,2,1),(1,2,-1),(2,1,1),(2,1,1)))
ZFRAME=((((0,-1,1),(1,-1,0),(1,-1,1)),((-1,-1,0),(0,-1,-1),(1,1,1))),(((0,1,1),(1,-1,-1),(1,0,-1)),((1,0,1),(1,-1,1),(0,1,-1))))
F2FRAME=(((15,2,7,4),(8,3,9,5)),((9,6,5,8),(7,2,6,15)))


def add(a,b,z,p):return tuple((x+z*y)%p if p else x+z*y for x,y in zip(a,b))
def unit(i,n):return tuple(int(i==j)for j in range(n))
def bits(a,n):return tuple((a>>j)&1 for j in range(n))
def mul(z,a):return tuple(z*x for x in a)
def normalize(a):
    g=gcd(*a);return tuple(x//g*next(y//abs(y)for y in a if y)for x in a)


def make_Z():
    bases=[]
    for path in ZPATHS:
        B=[unit(i,3)for i in range(3)];C=B.copy()
        for i,j,z in path:
            B[i]=add(B[i],B[j],z,0);C[j]=add(C[j],C[i],-z,0)
            assert all(max(map(abs,a))<=3 for a in B+C)
        bases.append((tuple(B),tuple(C)))
    assert tuple(bases)==ZFRAME
    return tuple(bases)


def run(p):
    n=3 if not p else 4;x,y=unit(0,2),unit(1,2);a=add(x,y,1,p);e=unit(0,n)
    frames=make_Z() if not p else tuple(tuple(tuple(bits(v,n)for v in U)for U in V)for V in F2FRAME)
    T=[(a,e,e)]+[(mul(s,x),b,c)for s,(U,V) in zip((1,1 if p else -1),frames)for b,c in zip(U,V)];initial=len(T);moves=0;counts=[initial];coeff=0;tests=0;max_amp=1
    def ev(seq):
        return [sum(a[i]*b[j]*c[k]for a,b,c in seq)%p if p else sum(a[i]*b[j]*c[k]for a,b,c in seq)for i,j,k in product(range(2),range(n),range(n))]
    for U,V in combinations(T,2):assert sum(normalize(a)==normalize(b)for a,b in zip(U,V))<2;tests+=1
    assert ev(T)==ev([(a,e,e)])
    def move(K,R):
        nonlocal moves,coeff,max_amp
        assert 1<=len(K)<=2 and len(R)<=len(K)
        assert ev([T[i]for i in K])==ev(R);moves+=1;coeff+=2*n*n
        for i,j in enumerate(K):T[j]=R[i]if i<len(R)else None
        max_amp=max(max_amp,max((abs(q) for t in R for v in t for q in v),default=0));counts.append(sum(t is not None for t in T))
    def shear(i,j,s):
        a,b,c=T[i];d,u,v=T[j];assert a==d
        move((i,j),[(a,add(b,u,s,p),c),(d,u,add(v,c,-s,p))])
    keys=[]
    for h in range(2):
        J=list(range(1+h*n,1+(h+1)*n))
        if p:
            for i in range(n):
                j=next(j for j in range(i,n)if T[J[j]][1][i]);J[i],J[j]=J[j],J[i]
                for j in range(n):
                    if j!=i and T[J[j]][1][i]:shear(J[j],J[i],1)
        else:
            for i,j,z in reversed(ZPATHS[h]):shear(J[i],J[j],-z)
        assert all(T[J[i]][1:]==(unit(i,n),unit(i,n))for i in range(n));keys.append(J)
    for i in range(1,n):move((keys[0][i],keys[1][i]),[])
    move((0,keys[1][0]),[(y,e,e)])
    assert ev([v for v in T if v])==ev([(y,e,e),(x,e,e)])
    assert counts==sorted(counts,reverse=True) and max_amp<=(1 if p else 3)
    return dict(ring='F2' if p else'Z',initial=initial,entry_pair_irreducibility_checks=tests,counts=counts,local_moves=moves,all_local_coefficients=coeff,max_abs_factor=max_amp)

if __name__=='__main__':print(json.dumps([run(0),run(2)],sort_keys=True))
