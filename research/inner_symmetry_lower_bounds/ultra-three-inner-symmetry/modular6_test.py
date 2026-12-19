#!/usr/bin/env python3
"""S3 regular 22-term multiplication in F4 and normal Sylow C3 regression in F3."""
from itertools import product
from collections import Counter
import json,argparse
zero=0;one=1;Z=(1,2,3)
def fmul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x&4:x^=7
        y>>=1
    return z
def fsum(xs):
    y=0
    for x in xs:y^=x
    return y
def dot(x,y):return fsum(fmul(a,b) for a,b in zip(x,y))
G=list(product((1,2),range(3)))
def group(g,h):c,d=g;a,b=h;return (c*a%3,(d+c*b)%3)
ST=(
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),((0,0,1,1),(1,0,0,0),(0,0,1,1)),
 ((1,0,0,0),(0,1,0,1),(0,1,0,1)),((0,0,0,1),(1,0,1,0),(1,0,1,0)),
 ((1,1,0,0),(0,0,0,1),(1,1,0,0)),((1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,1),(0,0,1,1),(1,0,0,0)))
def build():
    Q=[];B=[] # char 2 has 1/3=1.
    for a,b in G:
        rr=[];bb=[]
        for x,reps in ((0,(1,)),(1,(1,2))):
            for h in (1,2):
                for t in reps:
                    k=h*x*b%3
                    rr.append(Z[k] if a==h*t%3 else 0)
                    bb.append(Z[-k%3] if a==h*t%3 else 0)
        Q.append(rr);B.append(bb)
    V=list(zip(*B))
    for i,j in product(range(6),repeat=2):assert dot(Q[i],[v[j] for v in V])==int(i==j)
    terms=[]
    def term(ix,L,R,W):
        d=len(ix)
        u=tuple(dot(L[i*d:(i+1)*d],[Q[j][s] for s in ix]) for i,j in product(range(2),range(6)))
        v=tuple(dot([R[2*l+k] for l in range(d)],[V[s][j] for s in ix]) for j,k in product(range(6),range(2)))
        terms.append((u,v,tuple(W)))
    for s,i,k in product(range(2),repeat=3):
        term([s],[int(i==j) for j in range(2)],[int(k==j) for j in range(2)],[int(r==2*i+k) for r in range(4)])
    for ix in ((2,3),(4,5)):
        for t in ST:term(ix,*t)
    return terms
def eqrank(A):
    D={}
    for x in A:
        x=list(x)
        for i in range(len(x)):
            v=x[i]
            if not v:continue
            if i not in D:D[i]=[z*pow(v,-1,3)%3 for z in x];break
            x=[(w-v*z)%3 for w,z in zip(x,D[i])]
    return len(D)
def sylow_regression():
    # A two-generator orbit span in the sum of two coordinate C3 modules.
    rows=list(product(range(3),repeat=6));cl=[];go=[]
    for x in rows:
        cl.append((sum(x[:3])%3,sum(x[3:])%3))
        go.append([x[s:3]+x[:s]+x[3+s:]+x[3:3+s] for s in range(3)])
    hist=Counter()
    for i,j in product(range(len(rows)),repeat=2):
        if j<i:continue
        r=eqrank(go[i]+go[j]);s=eqrank([cl[i],cl[j]])
        assert r>=3*s;hist[r-3*s]+=1
    return dict(p=3,checks=sum(hist.values()),gap_histogram=dict(sorted(hist.items())))
def full(t):
    x,y,z=t
    return tuple(fmul(fmul(a,b),c) for a,b,c in product(x,y,z))
def check(ts):
    D=Counter(map(full,ts));assert len(D)==len(ts)==22
    equations=0
    for i,j,z in product(range(12),range(12),range(4)):
        row,a=divmod(i,6);b,k=divmod(j,2)
        assert fsum(fmul(fmul(x[i],y[j]),w[z]) for x,y,w in ts)==int(a==b and z==2*row+k)
        equations+=1
    acts=[]
    for g in G:
        per=[G.index(group(g,h)) for h in G]
        images=[(tuple(x[6*i+per[j]] for i,j in product(range(2),range(6))),
                 tuple(y[2*per[j]+k] for j,k in product(range(6),range(2))),z) for x,y,z in ts]
        assert Counter(map(full,images))==D
        acts.append(dict(element=g,fixed=sum(full(x)==full(y) for x,y in zip(ts,images))))
    return dict(shape=(2,6,2),ring='F2[z]/(z²+z+1)',products=22,equations=equations,weighted_actions=acts,sylow_regression=sylow_regression())
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--factors',action='store_true');f=p.parse_args()
    ts=build();m=check(ts)
    print(json.dumps(dict(metadata=m,factors=ts) if f.factors else m,indent=2))
