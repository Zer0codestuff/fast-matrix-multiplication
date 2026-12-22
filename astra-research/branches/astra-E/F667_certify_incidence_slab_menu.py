"""Exact dyadic grid certificate of mixed-length masked-incidence rectangle exponent."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import comb
import json
D=2**72
alpha=Q(628823,10**6)
cut=Q(3587,1000)
slabs=[(3,0),(5,0),(6,1),(8,1),(11,2)]
def quant(q): return q.numerator//q.denominator
def over(q): return -quant(-q)
def bm(x,y): return ((x[0]*y[0])//D, -((-x[1]*y[1])//D))
def ipow(x,n):
    r=(D,D)
    while n:
        if n&1:r=bm(r,x)
        x=bm(x,x)
        n//=2
    return r
@lru_cache(None)
def log_bounds(n):
    k=n.bit_length()-1
    def atan(y):
        v=(y-1)/(y+1)
        lo=2*sum(v**(2*i+1)/(2*i+1) for i in range(32))
        hi=lo+2*v**65/(65*(1-v*v))
        return lo,hi
    a,b=atan(Q(2))
    c,d=atan(Q(n,1<<k))
    return k*a+c,k*b+d
@lru_cache(None)
def power(n,u,scale=alpha,sh=16):
    if n==1:return (D,D)
    l,h=log_bounds(n)
    bot=quant(l*scale*u*D/sh); top=over(h*scale*u*D/sh)
    assert 0<=bot<=top<D
    term=(D,D)
    lo=hi=D
    for s in range(1,17):
        b,t=bm(term,(bot,top))
        term=(b//s,-((-t)//s))
        if s&1:lo,hi=lo-term[1],hi-term[0]
        else:lo,hi=lo+term[0],hi+term[1]
        if s==15:lb=lo
    return tuple(n*x for x in ipow((lb,hi),sh))
def mirror(p):
    return Counter({tr[::-1]:v for tr,v in p.items()})
A={
    'P0':(1,Counter([(1,1,2),(2,1,1)])),
    'P1':(1,Counter([(1,1,1),(1,2,1),(1,1,1)])),
    'Seven':(2,Counter([(1,1,1),(1,2,1),(1,2,1),(1,4,1),(1,1,2),(3,1,1),(1,1,2)])),
}
A['SevenMirror']=(2,mirror(A['Seven'][1]))
def slab_formula(d,t):
    h=Counter()
    for s in range(t+1):
        for v in range(d-s+1):
            h[(1,2**v,1)]+=comb(d,s)*comb(d-s,v)
    for k in range(t+1,d+1):
        h[(sum(comb(k,s) for s in range(t+1,k+1)),1,2**(d-k))]+=comb(d,k)
    return h
def slab_explicit(d,t):
    B=[]
    for i in range(2**d):
        if i.bit_count()>t:continue
        ss=((1<<d)-1)^i
        j=ss
        while True:
            k=j
            ks=[]
            while True:
                ks.append(k|i)
                if not k:break
                k=(k-1)&j
            B.append(((i,),tuple(ks),(i|j,)))
            if not j:break
            j=(j-1)&ss
    for k in range(2**d):
        I=[]
        i=k
        while True:
            if i.bit_count()>t:I.append(i)
            if not i:break
            i=(i-1)&k
        if not I:continue
        ss=((1<<d)-1)^k
        j=ss
        J=[]
        while True:
            J.append(j|k)
            if not j:break
            j=(j-1)&ss
        B.append((tuple(I),(k,),tuple(J)))
    return B
for d,t in slabs:
    p=slab_formula(d,t)
    assert sum(a*b*c*m for (a,b,c),m in p.items())==4**d
    if d<=6:
        B=slab_explicit(d,t)
        ref={(i,k,j) for i,k,j in product(range(2**d),repeat=3) if not(i&~k or k&~j)}
        assert Counter(len0 for b in B for len0 in product(*b))==Counter({e:1 for e in ref})
        assert p==Counter(tuple(map(len,b)) for b in B)
    A['Slab%d,%d'%(d,t)]=(d,p)
    A['Slab%d,%dMirror'%(d,t)]=(d,mirror(p))
@lru_cache(None)
def moments(u,v):
    w=1-u-v
    assert min(u,v,w)>=0
    ans={}
    for l,(d,p) in A.items():
        total=0
        for (i,k,j),m in p.items():
            total+=m*bm(bm(power(i,u),power(k,v)),power(j,w))[1]
        ans[l]=total
    return ans
def mid(a,b):return tuple((a0+b0)/2 for a0,b0 in zip(a,b))
if __name__=='__main__':
    Q0,Q1=Q(0),Q(1)
    stack=[(((Q0,Q0),(Q1,Q0),(Q0,Q1)),0)]
    nodes=0
    depth=0
    accepted=Counter()
    while stack:
        T,k=stack.pop()
        nodes+=1
        depth=max(depth,k)
        vals=[moments(*p) for p in T]
        ok=next((x for x,(d,p) in A.items() if max(row[x] for row in vals)<=cut**d*D),None)
        if ok:
            accepted[ok]+=1
            continue
        assert k<20,(T,k,vals)
        A0,B,C=T
        H,E,F=mid(A0,B),mid(B,C),mid(C,A0)
        stack += [((A0,H,F),k+1),((H,B,E),k+1),((F,E,C),k+1),((H,E,F),k+1)]
    print(json.dumps(dict(gamma_exponent=str(alpha),per_bit_factor=str(cut),nodes=nodes,max_depth=depth,
        accepting_actions=accepted, exact_box_replays=[(d,t) for d,t in slabs if d<=6], width_formula_checked=slabs,
        method='Convexity at each triangle; integer intervals at vertices via scaled alternating Taylor and elementary atanh enclosures for log.'),indent=2))
