#!/usr/bin/env python3
"""Verify centroid examples and the leading-support shadow bound."""
from itertools import product
from random import Random
from fractions import Fraction
import json
from slack import rr


def terms(r):
    H=lambda i,j:r+i*r+j
    return ([(H(j,k),j,k)for j,k in product(range(r),repeat=2)]
           +[(i,H(k,i),k)for i,k in product(range(r),repeat=2)]
           +[(i,j,H(i,j))for i,j in product(range(r),repeat=2)])


def pair_dimension(T,d):
    slices=[{}for _ in range(d)]; row=[{}for _ in range(d)]
    for j,i,k in T:
        assert j not in slices[k] and i not in row[k]
        slices[k][j]=i;row[k][i]=j
    Z=2*d*d;P=list(range(Z+1))
    def root(x):
        while P[x]!=x:
            P[x]=P[P[x]];x=P[x]
        return x
    for A,B in zip(slices,row):
        for i,j in product(range(d),repeat=2):
            x=d*d+i*d+A[j] if j in A else Z
            y=B[i]*d+j if i in B else Z
            P[root(x)]=root(y)
    return len({root(x)for x in range(Z+1)})-1


def explicit_central(T,r):
    H=lambda i,j:r+i*r+j
    total=0
    for i,j,k in product(range(r),repeat=3):
        heads=(H(j,k),H(k,i),H(i,j));legs=(i,j,k)
        for mode in range(3):
            S=[tuple(legs[c]if c==mode else x for c,x in enumerate(z))
               for z in T if z[mode]==heads[mode]]
            assert S==[legs]
            total+=1
    return total


def shadow(seed,D,p):
    R=Random(seed);tuples=list(product(*(range(d)for d in D)))
    ids={a:i for i,a in enumerate(tuples)}
    W=[[R.randrange(p)for _ in tuples]for _ in range(1+seed%9)]
    basis,piv=rr(W,len(tuples),p)
    shadows=[]
    for q in range(3):
        XY=list(product(*(range(D[i])for i in range(3)if i!=q)))
        def idx(x,j):return ids[x[:q]+(j,)+x[q:]]
        mats=[[row[idx(x,j)]for x in XY]for row,j in product(basis,range(D[q]))]
        _,Q=rr(mats,len(XY),p)
        projected={tuples[i][:q]+tuples[i][q+1:] for i in piv}
        assert projected<={XY[i]for i in Q}
        shadows.append(len(Q))
    assert len(piv)**2<=shadows[0]*shadows[1]*shadows[2]
    return len(piv)


def run():
    data=[]
    for r in range(1,13):
        T=terms(r);d=r+r*r
        p=[pair_dimension([s[q:]+s[:q]for s in T],d)for q in range(3)]
        assert p==[r**3+1]*3 and (r**3+1)**2<=d**3
        data.append(dict(r=r,mode_size=d,pair_dimensions=p,
                         explicit_unit_actions=explicit_central(T,r),
                         squared_sharpness_ratio=str(Fraction((r**3+1)**2,d**3))))
    tests=sum(shadow(seed,D,p)for (seed,D,p) in product(range(7),[(2,3,4),(3,3,3),(2,2,2)],(2,3,7)))
    return dict(cyclic_examples=data,random_shadow_fixtures=63,random_shadow_dimension_checks=tests)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
