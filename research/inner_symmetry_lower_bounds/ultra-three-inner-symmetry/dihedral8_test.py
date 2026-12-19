#!/usr/bin/env python3
"""Rational D8-regular 30-term witness and F2 V4 residue-pivot test."""
import itertools,collections,json,argparse
from affine12_test import signature
def build():
    G=list(itertools.product(range(4),range(2)))
    def mul(g,h):r,s=g;t,u=h;return ((r+(-1)**s*t)%4,(s+u)%2)
    R=((0,-1),(1,0));H=((1,0),(0,-1));I=((1,0),(0,1))
    def mm(A,B):return tuple(tuple(sum(A[i][r]*B[r][j] for r in range(2)) for j in range(2)) for i in range(2))
    def rho(g):
        r,s=g;a=I
        for _ in range(r):a=mm(a,R)
        if s:a=mm(a,H)
        return a
    Q=[]
    for r,s in G:
        a=rho((r,s))
        Q.append([(-1)**(x*r+y*s) for x,y in itertools.product(range(2),repeat=2)]+[v for row in a for v in row])
    inv=[[Q[j][i]*(1 if i<4 else 2) for j in range(8)] for i in range(8)]
    assert [[sum(Q[i][k]*inv[k][j] for k in range(8)) for j in range(8)] for i in range(8)]==[[8*int(i==j) for j in range(8)] for i in range(8)]
    ts=[]
    def term(ix,x,y,z):
        b=len(ix)
        u=tuple(sum(x[i*b+k]*Q[j][s] for k,s in enumerate(ix)) for i in range(2) for j in range(8))
        v=tuple(sum(y[2*k+i]*inv[s][j] for k,s in enumerate(ix)) for j in range(8) for i in range(2))
        ts.append((u,v,tuple(z)))
    for n in range(4):
        for i,k in itertools.product(range(2),repeat=2):
            term([n],[int(j==i) for j in range(2)],[int(j==k) for j in range(2)],[int(j==2*i+k) for j in range(4)])
    st7=[
        ((1,0,0,1),(1,0,0,1),(1,0,0,1)),((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
        ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
        ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
        ((0,1,0,-1),(0,0,1,1),(1,0,0,0))]
    for j in (4,6):
        for x,y,z in st7:term([j,j+1],x,y,z)
    return G,mul,ts
def sig(t):
    x,y,z=t
    # In y the repeated irrep has common content two, absorbed into z.
    a=next(abs(v) for v in y if v)
    assert a in (1,2) and all(t%a==0 for t in y)
    return signature((x,[q//a for q in y],[q*a for q in z]))
def rank(vec):
    d={}
    for x in vec:
        while x and x.bit_length() in d:x^=d[x.bit_length()]
        if x:d[x.bit_length()]=x
    return len(d)
def modules():
    def perm(w,g):return sum(((w>>i)&1)<<(i^g) for i in range(8))
    def top(w):return ((w&15).bit_count()%2)|(((w>>4).bit_count()%2)<<1)
    images=[tuple(perm(w,g) for g in range(4)) for w in range(256)]
    hist=collections.Counter()
    for x in range(256):
        for y in range(x,256):
            r=rank(images[x]+images[y]);s=rank([top(x),top(y)])
            assert r>=4*s
            hist[r-4*s]+=1
    return dict(generator_pairs=sum(hist.values()),gap_histogram=dict(sorted(hist.items())))
def check():
    G,mul,ts=build();S=collections.Counter(map(sig,ts));assert len(S)==len(ts)==30
    eq=0
    for i,j,z in itertools.product(range(16),range(16),range(4)):
        s=sum(x[i]*y[j]*w[z] for x,y,w in ts);r,a=divmod(i,8);b,k=divmod(j,2)
        assert s==8*int(a==b and z==2*r+k);eq+=1
    acts=[]
    for g in G:
        per=[G.index(mul(g,h)) for h in G]
        trans=[(tuple(x[8*i+per[j]] for i in range(2) for j in range(8)),tuple(y[2*per[j]+i] for j in range(8) for i in range(2)),z) for x,y,z in ts]
        assert collections.Counter(map(sig,trans))==S
        acts.append(dict(element=g,permutation=per,fixed=sum(sig(a)==sig(b) for a,b in zip(ts,trans))))
    return dict(shape=[2,8,2],products=30,common_denominator=8,equations=eq,symmetries=acts,modular_checks=modules())
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--factors',action='store_true');a=p.parse_args()
    print(json.dumps(dict(metadata=check(),factors=build()[2]) if a.factors else check(),indent=2))
