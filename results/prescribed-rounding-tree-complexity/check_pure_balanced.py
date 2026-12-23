#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random
import json

def pw(e):return F(1<<e) if e>=0 else F(1,1<<(-e))
def rn(x,p):
    x=F(x)
    if not x:return x
    sig=1 if x>0 else -1;x=abs(x)
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<pw(e):e-=1
    step=pw(e-p+1);q=x/step;a,b=divmod(q.numerator,q.denominator)
    return sig*step*(a+(2*b>q.denominator or (2*b==q.denominator and a%2)))
cnt=Counter()
class Chart:
    def __init__(self,p):
        self.p=p;self.g=3;self.m=1<<(p-1);self.u=pw(-p-1);self.h=8*self.u;self.T=2*self.m*self.u
        self.min=self.u/4;self.max=F(3)
        emins={8:-126,11:-14,24:-126,53:-1022,113:-16382}
        emaxs={8:127,11:15,24:127,53:1023,113:16383}
        if p in emins:assert self.min>=pw(emins[p]) and self.max<pw(emaxs[p])
    def check(self,x):
        if x:assert self.min<=abs(x)<=self.max and x/self.min==int(x/self.min),(self.p,x,self.min,self.max)
        cnt["normal_range_checks"]+=1
    def leaf(self,x):
        x=F(x);self.check(x);assert rn(x,self.p)==x
        cnt["exact_leaf_charts"]+=1;return x,x,1
    def merge(self,a,b):
        x,s,k=a;y,t,l=b;assert k==l
        self.check(x+y);z=rn(x+y,self.p);self.check(z)
        cnt["exact_grammar_merges"]+=1;return z,s+t,k+l
    def neg(self,a):return -a[0],-a[1],a[2]
    def side(self,a,v):
        # constant sibling with same number of leaves, all zeros except one.
        v=F(v);self.leaf(v);assert a[2]&(a[2]-1)==0;return v,v,a[2]
    def shift(self,a,v):return self.merge(a,self.side(a,v))
    def reset(self,a,kind):
        m,u,h,T=self.m,self.u,self.h,self.T
        lo=(m+(kind=="OR"))*h
        assert a[0] in (lo,lo+h)
        b=self.shift(a,-lo)
        assert b[0] in (0,h)
        c=T-h/2+(3 if kind=="AND" else 1)*u
        z=self.shift(b,c)
        if kind=="AND":
            e=self.shift(b,c-m*u);out=self.merge(z,self.neg(e))
        else:
            e=self.shift(b,c+(m+1)*u);out=self.merge(e,self.neg(z))
        low=(m+(kind=="OR"))*u
        assert out==(low+(a[0]!=lo)*u,low,8*a[2])
        cnt["reset_cases"]+=1;return out
    def bit(self,x,y):
        m,w=self.m,self.u/2
        bank=[(m+1)*w,0,w/2*(1-x),w/2*x*(1-y),m*w,0,w/2*x*y,0]
        A=[self.leaf(z) for z in bank]
        while len(A)>1:A=[self.merge(A[i],A[i+1]) for i in range(0,len(A),2)]
        a=A[0];assert a==(m*self.u+(1-x*y)*self.u,(2*m+F(3,2))*w,8)
        cnt["bit_cases"]+=1;return a
    def fold(self,items,default,kind,sz):
        # items: exceptional leaves indexed in [0,sz); uniform default all others.
        assert sz>=1 and sz&(sz-1)==0
        level=0
        while sz>1:
            parents=set(i//2 for i in items)
            z=self.merge(default,default)
            pairs={i:self.merge(items.get(2*i,default),items.get(2*i+1,default)) for i in parents}
            level+=1;sz//=2
            if level%self.g==0:
                z=self.reset(z,kind);pairs={i:self.reset(a,kind) for i,a in pairs.items()}
            items={i:a for i,a in pairs.items() if a!=z};default=z
        assert level%self.g==0
        return items.get(0,default)
    def padded(self,n):
        Q=1<<self.g;k=1
        while k<n:k*=Q
        return k

cnt=Counter();rng=Random(882115)
for p,emax in ((8,127),(11,15),(24,127),(53,1023),(113,16383)):
    c=Chart(p)
    g=c.g;u=c.u;m=c.m
    # Full IEEE RNE overflow: unbounded-exponent rounding beyond largest exponent => +inf.
    INF='positive_infinity'
    def add(a,b):
        if a==INF or b==INF:return INF
        assert a>=0 and b>=0
        z=rn(a+b,p)
        return INF if z>=pw(emax+1) else z
    # Construct arbitrarily many flag occurrences symbolically with genuine same-format additions.
    z=u;h=0
    while z!=INF:
        assert z>0;z=add(z,z);h+=1;cnt['uniform_overflow_merges']+=1
        assert add(0,z)==z
    assert add(z,z)==INF and add(0,0)==0
    for n,d in ((1,1),(3,2),(4,5),(5,9)):
        D=max(1<<g,c.padded(d));R=1<<((n-1).bit_length())
        K=16*R*D*(1<<(3*((D.bit_length()-1)//g)))
        bt=c.bit(0,0);bf=c.bit(1,1)
        def candidate(b,default):
            z=c.shift(c.fold(b,default,"AND",D),-m*u)
            assert z[1]==0 and z[0] in (0,u) and z[2]*R==K
            cnt['exact_zero_candidate_charts']+=1;return z[0]
        dummy=candidate({},bf);assert dummy==0
        for trial in range(5):
            X,Y,Z=[[[rng.randrange(2) for l in range(d)] for i in range(n)] for _ in range(3)]
            for i,j in product(range(n),repeat=2):
                out=[candidate({l:c.bit(X[i][l]*Z[t][l],Y[j][l]) for l in range(d)},bt) for t in range(n)]
                expected=[not any(X[i][l]*Y[j][l]*Z[t][l] for l in range(d)) for t in range(n)]
                assert [z==u for z in out]==expected
                for flag in range(2):
                    # Isolate any one true candidate or retain all candidates.
                    A=out[:] if flag==0 else [u if t==next((k for k,x in enumerate(expected) if x),-1) else F(0) for t in range(n)]
                    A += [F(0)]*(R-n)
                    positive=any(A);unique=sum(x==u for x in A)<=1
                    while len(A)>1:
                        A=[add(a,b) for a,b in zip(A[::2],A[1::2])]
                        if unique:assert set(A)<={0,u}
                        cnt['explicit_final_merges']+=len(A)
                    assert (A[0]!=0)==positive
                    cnt['finite_flag_cases' if unique else 'unpromised_flag_cases']+=1
for k in range(1,2049):
    q=F(1,1<<(k-1).bit_length())
    prob=k*q*(1-q)**(k-1)
    assert prob>=F(1,6) # weaker rational than 1/(2e)
    cnt['isolation_probability_checks']+=1
# Exact exhaustive triple isolation event inclusion on small arbitrary hypergraphs.
# Enumerating all sample sets, any chained three-isolation event leaves exactly one triple.
for n in (1,2,3):
    alltr=list(product(range(n),repeat=3))
    for rep in range(30):
        E={t for t in alltr if rng.randrange(2)}
        if not E:continue
        Xvalid={t[0] for t in E}
        for maskx,masky,maskz in product(range(1,1<<n),repeat=3):
            xs={x for x in Xvalid if maskx>>x&1}
            if len(xs)!=1:continue
            x=next(iter(xs));ys={j for i,j,k in E if i==x and masky>>j&1}
            if len(ys)!=1:continue
            y=next(iter(ys));zs={k for i,j,k in E if i==x and j==y and maskz>>k&1}
            if len(zs)!=1:continue
            assert len([t for t in E if all(s>>a&1 for s,a in zip((maskx,masky,maskz),t))])==1
            cnt['chained_isolation_events']+=1
print(json.dumps(dict(sorted(cnt.items())),indent=2))
