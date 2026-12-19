#!/usr/bin/env python3
"""Exact unequal-moment and central-Koszul witness replays."""
from collections import defaultdict
from fractions import Fraction
import hashlib
import itertools
import json
import math
import random


def rank(rows, p):
    piv = {}
    for raw in rows:
        row = {j:x%p for j,x in raw.items() if x%p}
        while row:
            j = min(row)
            if j not in piv:
                inv = pow(row[j], -1, p)
                piv[j] = {i:x*inv % p for i,x in row.items()}
                break
            c = row[j]
            for i,x in piv[j].items():
                s = (row.get(i,0)-c*x)%p
                if s:
                    row[i] = s
                elif i in row:
                    del row[i]
    return len(piv)


def koszul(slices):
    a,n=len(slices),len(slices[0])
    p=(a-1)//2
    source=list(itertools.combinations(range(a),p))
    target=list(itertools.combinations(range(a),p+1))
    cols={z:t for t,z in enumerate(source)}
    for dest in target:
        for i in range(n):
            row={}
            for r,h in enumerate(dest):
                sub=dest[:r]+dest[r+1:]
                base=n*cols[sub]
                for j,v in enumerate(slices[h][i]):
                    if v:
                        row[base+j]=(-1)**r*v
            yield row


def seed(e, kind):
    a=2*e-1
    if kind=='short':
        n=e
        return [[[i**(u+v) for v in range(n)] for u in range(n)] for i in range(1,a+1)]
    if kind=='square':
        n=a
        out=[]
        for i in range(1,a+1):
            m=[[i**(u+v) for v in range(a)] for u in range(e)]
            m += [[(v*i**(u+v-1) if v else 0) for v in range(a)] for u in range(e-1)]
            out.append(m)
        return out
    assert a==5 and kind=='four'
    rand=random.Random(9206)
    return [[[rand.randrange(2) for _ in range(4)] for _ in range(4)] for _ in range(5)]


def kr_record(e, kind,p=1009):
    t=seed(e,kind)
    a,n=len(t),len(t[0])
    r=rank(koszul(t),p)
    assert r==n*math.comb(a,(a-1)//2)
    return dict(a=a,n=n,kind=kind,koszul_rank=r,pure_term_rank=math.comb(a-1,(a-1)//2),
                prime=p,integer_tensor_sha256=hashlib.sha256(json.dumps(t,separators=(',',':')).encode()).hexdigest())


def endpoints():
    tested=0
    for a,b,c in itertools.combinations_with_replacement(range(1,27),3):
        q=a*b+c
        x,y,z=Fraction(a*c+b,q),Fraction(b*c+a,q),Fraction(a*b*c+1,q)
        d=(a,b,c)
        p={(0,0,0):Fraction(1), (1,1,1):Fraction(1,a*b*c)}
        for j,t in enumerate((x,y,z)):
            s=[0,0,0]
            s[j]=1
            p[tuple(s)]=t/d[j]
            complement=tuple(1-u for u in s)
            p[complement]=t/math.prod(d[i] for i,u in enumerate(complement) if u)
        mass=[]
        for state in itertools.product((0,1),repeat=3):
            mass.append(sum((-1)**(sum(s)-sum(state))*p[s] for s in p
                            if all(i<=j for i,j in zip(state,s))))
        assert min(mass)>=0 and sum(mass)==1
        assert (1+x+y+z)*q==(a+1)*(b+1)*(c+1)
        tested+=1
    return tested


def moments(dims,seed):
    a,b,c=dims
    dims=(2,2,a,b,c)
    rand=random.Random(seed)
    v={k:rand.randrange(-2,3) for k in itertools.product(*[range(x) for x in dims])}
    cache={}
    def purity(sub):
        sub=tuple(sorted(sub))
        if sub not in cache:
            rows=defaultdict(dict)
            for k,value in v.items():
                rows[tuple(k[i] for i in sub)][tuple(k[i] for i in range(5) if i not in sub)]=value
            rows=[list(r.values()) for r in rows.values()]
            cache[sub]=sum(sum(a*b for a,b in zip(u,w))**2 for u in rows for w in rows)
        return cache[sub]
    lam=0
    eta=purity([0])+purity([1])
    for s in itertools.product((0,1),repeat=3):
        S=[0]+[i+2 for i,v in enumerate(s) if v]
        v0=purity(S)
        assert v0==purity(set(range(5))-set(S))
        lam+=v0
    assert lam*(a*b+c)<=eta*(a+1)*(b+1)*(c+1)
    return dict(shape=[a,b,c],lambda_sum=lam,eta=eta)


if __name__=='__main__':
    data=dict(endpoint_shapes=endpoints(),
              fourth_moment_checks=[moments(d,i) for i,d in enumerate(((1,1,2),(1,3,5),(2,3,4),(3,4,5),(4,5,6)))],
              exact_koszul_seeds=[kr_record(e,k) for e,k in ((2,'short'),(2,'square'),(3,'short'),(3,'four'),(3,'square'),(4,'short'),(4,'square'),(5,'short'),(5,'square'))])
    print(json.dumps(data,indent=2,sort_keys=True))
