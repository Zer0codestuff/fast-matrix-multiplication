#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb
from itertools import product
import json,itertools

def add(a,b):
    v=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while v and not v[-1]:v.pop()
    return v
def scale(a,c):return [x*c for x in a] if c else []
def mul(a,b):
    if not a or not b:return []
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:v[i+j]+=x*y
    return v
def div(a,b):
    a=list(a)
    out=[0]*max(0,len(a)-len(b)+1)
    assert b[-1]==1
    while len(a)>=len(b):
        j=len(a)-len(b);z=a[-1];out[j]=z
        for i,v in enumerate(b):a[i+j]-=z*v
        while a and not a[-1]:a.pop()
    return out,a
def rem(a,b):return div(a,b)[1]
def deriv(a):return [(i+1)*x for i,x in enumerate(a[1:])]
def shift(a,c):
    out=[0]*len(a)
    for i,b in enumerate(a):
        for j in range(i+1):out[j]+=b*comb(i,j)*c**(i-j)
    return out
def fold(d):
    if d==0:return [1]
    a,b=[1],[-1,1]
    for _ in range(1,d):a,b=b,add([0]+b,scale(a,-1))
    return b
def vp(x,p):
    if not x:return float('inf')
    u,v=Q(x).numerator,Q(x).denominator;j=0
    while u%p==0:u//=p;j+=1
    while v%p==0:v//=p;j-=1
    return j
def localval(a,p,d):return min(vp(c,p)+Q(j,d) for j,c in enumerate(a) if c)
def coeff(a,i):return a[i] if i<len(a) else 0
def mat(a,f):
    d=len(f)-1
    cols=[rem([0]*j+a,f) for j in range(d)]
    return [[Q(coeff(c,i)) for c in cols] for i in range(d)]
def invert(a,f):
    d=len(f)-1
    R=[row+[Q(i==0)] for i,row in enumerate(mat(a,f))]
    for i in range(d):
        k=next(k for k in range(i,d) if R[k][i])
        R[i],R[k]=R[k],R[i]
        z=R[i][i];R[i]=[x/z for x in R[i]]
        for k in range(d):
            if k!=i:
                z=R[k][i];R[k]=[x-z*y for x,y in zip(R[k],R[i])]
    return [r[-1] for r in R]

def powr(a,e,f):
    w=[1]
    for _ in range(e):w=rem(mul(w,a),f)
    return w

def smith(A,f,p):
    ee=len(f)-1;rows=[[list(a) for a in r] for r in A];N=len(rows)
    def val(a):return localval(a,p,ee) if a else float('inf')
    exp=[]
    for j in range(N):
        k,l=min(((k,l) for k in range(j,N) for l in range(j,N)),key=lambda t:val(rows[t[0]][t[1]]))
        rows[j],rows[k]=rows[k],rows[j]
        for r in rows:r[j],r[l]=r[l],r[j]
        z=rows[j][j];v=val(z); w=invert(z,f)
        exp.append(v)
        for k in range(j+1,N):
            if rows[k][j]:
                a=rem(mul(rows[k][j],w),f)
                assert val(a)>=0
                for l in range(j,N):rows[k][l]=add(rows[k][l],scale(rem(mul(a,rows[j][l]),f),-1))
        assert not any(rows[k][j] for k in range(j+1,N))
    assert sorted(exp)==exp
    return exp

data=[];pairs=0
for p,k,hmax in [(3,1,4),(3,2,2),(5,1,3),(7,1,3),(11,1,2),(13,1,2)]:
    d=(p**k-1)//2
    f=shift(fold(d),-2)
    top,tail=div(f,shift(fold((p**(k-1)-1)//2),-2))
    assert not tail
    alpha=rem([-2,1],top)
    s0,s1=[2],scale(alpha,-1);roots=[]
    for j in range(1,d+1):
        a=scale(s1,-1)
        def eval_a(f,a):
            r=[]
            for x in f[::-1]:r=rem(add(mul(r,a),[x]),top)
            return r
        assert not eval_a(f,add(a,[2]))
        assert a not in roots
        roots.append(a);s0,s1=s1,rem(add(mul(scale(alpha,-1),s1),scale(s0,-1)),top)
    V=[[powr(a,i,top) for i in range(d)] for a in roots]
    b=smith(V,top,p)
    assert sum(b)==Q(d*k-k,2)
    for a,z in itertools.combinations(roots,2):
        assert localval(add(a,scale(z,-1)),p,len(top)-1)<=Q(2,p-1)
        pairs+=1
    hs=[]
    for h in range(2,hmax+1):
        Vh=[[V[a][j] for j in range(d)] for a in range(d)]
        for t in range(h-1):
            Vh=[[rem(mul(u,v),top) for u in row for v in vrow] for row in Vh for vrow in V]
        bh=smith(Vh,top,p)
        want=sorted(sum(t) for t in itertools.product(b,repeat=h))
        assert bh==want
        hs.append(dict(h=h,N=d**h,max_val=str(max(bh))))
    data.append(dict(p=p,k=k,d=d,smith_exp_val=list(map(str,b)),powers=hs))
print(json.dumps(dict(status='PASS',pair_root_difference_checks=pairs,fixtures=data),indent=2))
