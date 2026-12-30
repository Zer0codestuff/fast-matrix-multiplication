#!/usr/bin/env python3
"""Exact finite checks for the randomized comparison-only intersection theorem."""
from collections import Counter
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import permutations, combinations, product
from math import comb, factorial
import random,json

checks=Counter()
def check(name,cond):
    if not cond: raise AssertionError(name)
    checks[name]+=1

def sign(x,y):return (x>y)-(x<y)

# Strict-block layout, physical pair comparisons before/after the planting.
def block_sizes(n,k):
    return [n//k+(j<n%k) for j in range(k)]
def make_layout(n,k):
    A=[0]*(n-k*(k+1)//2)+[j*(n+1) for j in range(1,k+1) for _ in range(j)]
    assert len(A)==n
    B=[]; top=[]
    for j,b in enumerate(block_sizes(n,k),1):
        B.extend(range((j-1)*(n+1)+1,(j-1)*(n+1)+b+1))
        top.append(B[-1])
    return A,B,top

rng=random.Random(63192)
for n in range(2,81):
    for k in range(1,min(6,n)+1):
        if k*(k+1)//2>=n:continue
        A,B,top=make_layout(n,k)
        for t in range(2):
            a=list(A);b=list(B);rng.shuffle(a);rng.shuffle(b)
            for j in range(k):
                planted=[(j+1)*(n+1) if x==top[j] else x for x in b]
                V=a+b;W=a+planted
                changes=0
                for x,y in combinations(range(2*n),2):
                    predicted=x<n<=y and a[x]==(j+1)*(n+1) and b[y-n]==top[j]
                    observed=sign(V[x],V[y])!=sign(W[x],W[y])
                    check("literal_plant_comparison_change",observed==predicted)
                    if observed:
                        check("literal_plant_new_equality",W[x]==W[y])
                        changes+=1
                check("literal_plant_count",changes==j+1 and len(set(planted))==n)
                check("literal_one_common_key",set(a)&set(planted)=={(j+1)*(n+1)})

# Exhaust rank permutations for anchored and unanchored forests.
for n in range(2,9):
    perms=list(permutations(range(n)))
    for k in range(1,n+1):
        sizes=block_sizes(n,k)
        B=[j for j,s in enumerate(sizes) for _ in range(s)]
        bm=max(sizes)
        for a in range(1,n//4+1):
            # A negative endpoint -1-j denotes the fixed anchor j.
            candidate=[[(2*i,2*i+1) for i in range(a)],
                       [(i,i+1) for i in range(a)],
                       [(-1,i) for i in range(a)],
                       [(-1-(i%k),i) for i in range(a)],
                       [(-1,0)]+[(i,i+1) for i in range(a-1)]]
            def block(x,p):return -1-x if x<0 else B[p[x]]
            for forest in candidate:
                count=sum(all(block(x,p)==block(y,p) for x,y in forest) for p in perms)
                check("anchored_forest_exact_bound",F(count,factorial(n))<=F(2*bm,n)**a)
                check("anchored_forest_k_bound",F(count,factorial(n))<=F(4,k)**a)

# Exact optional exposure maximization: give stopping rule even full
# revealed ranks, and maximize P(top found) - 4 E[exposures]/b.
# State t=number exposed, hit=top already found. Stop or expose one more.
for b in range(1,201):
    c=F(4,b)
    f0=f1=F(1) # at t=b, only hit state actually possible
    for t in reversed(range(b)):
        hit_value=max(F(1),f1-c)
        p=F(1,b-t)
        unhit=max(F(0),p*f1+(1-p)*f0-c)
        if t==b-1:check("hazard_last_exposure",unhit==max(F(0),1-c))
        f0,f1=unhit,hit_value
        check("hazard_exact_state_range",0<=f0<=1 and f1==1)
    check("hazard_all_optional_policies",f0==0)

# Test the transcript first-touch coupling for an adaptive policy,
# including within-list comparisons, two fresh endpoints, and adaptive
# physical label choices. Actual permuted-array ranks vs virtual rank streams.
def proc(A,B,virtual):
    n,m=len(A),len(B); arrays=(A,B)
    touched=[{},{}]; log=[]
    def expose(z):
        i,p=z
        if p not in touched[i]:
            touched[i][p]=arrays[i][len(touched[i])] if virtual else arrays[i][p]
        return touched[i][p]
    def comp(x,y):
        u=expose(x);v=expose(y);r=sign(u,v);log.append((x,y,r));return r
    def fresh(i,h):
        a=[p for p in range(len(arrays[i])) if p not in touched[i]]
        return (i,a[h%len(a)]) if a else None
    x=(0,0); y=(1,m-1)
    r=comp(x,y)
    if r==0:return tuple(log)
    for t in range(n+m):
        i=(t+int(r>0))%2
        f=fresh(i,t+3*int(r<0));g=fresh(1-i,t+1)
        if f is None and g is None:break
        if f is None:f=g
        if t%3==0:
            z=fresh(f[0],t+1)
            if z==f:z=None
            if z is None:z=y if f[0]==0 else x
        elif t%3==1 and g is not None and g!=f:z=g
        else:z=y if f[0]==0 else x
        r=comp(f,z)
        if f[0]!=z[0] and r==0:break
        if f[0]==0:x=f
        else:y=f
    return tuple(log)
profiles=[([0,1],[1,2]),([0,0,1],[1,2,2]),([0,1,2,2],[0,3,4]),
          ([2,3,4,0],[1,1,1,5]),([0,0,2,3,5],[1,2,2,4,5])]
for A,B in profiles:
    ac=Counter();vc=Counter()
    for a in permutations(A):
        for b in permutations(B):
            ac[proc(a,b,False)]+=1;vc[proc(a,b,True)]+=1
    check("first_touch_transcript_histogram",ac==vc)
    checks["literal_first_touch_runs"]+=sum(ac.values())+sum(vc.values())

# Exact sampled cross-match monotonicity on all small multisets.
for n in range(1,5):
    for m in range(1,5):
        for a in product(range(3),repeat=n):
            if tuple(sorted(a))!=a:continue
            for b in product(range(3),repeat=m):
                if tuple(sorted(b))!=b:continue
                old=F(0)
                for r in range(1,max(n,m)+1):
                    ar=list(combinations(range(n),min(r,n)))
                    br=list(combinations(range(m),min(r,m)))
                    hit=sum(bool({a[x] for x in xset}&{b[y] for y in yset}) for xset in ar for yset in br)
                    p=F(hit,len(ar)*len(br))
                    check("sample_match_monotonicity",p>=old);old=p
                check("sample_match_full",old==bool(set(a)&set(b)))

# Actual comparison algorithms (no dictionary/packing used by them).
class Cmp:
    def __init__(self,a,b):self.arr=(a,b);self.n=0
    def compare(self,x,y):
        self.n+=1;return sign(self.arr[x[0]][x[1]], self.arr[y[0]][y[1]])
    def sort(self,X):return sorted(X,key=cmp_to_key(self.compare))
def cross(c,X):
    Z=c.sort(X);start=0
    while start<len(Z):
        j=start+1
        while j<len(Z) and c.compare(Z[start],Z[j])==0:j+=1
        a=next((x for x in Z[start:j] if x[0]==0),None)
        b=next((x for x in Z[start:j] if x[0]==1),None)
        if a is not None and b is not None:return a,b
        start=j
    return None

def universal(a,b,rng):
    c=Cmp(a,b);r=1
    while True:
        X=[(0,j) for j in rng.sample(range(len(a)),min(r,len(a)))]+[(1,j) for j in rng.sample(range(len(b)),min(r,len(b)))]
        res=cross(c,X)
        if res is not None or r>=max(len(a),len(b)):return res,c.n
        r*=2

def select(X,k,c):
    if len(X)<=5:return c.sort(X)[k]
    med=[c.sort(X[j:j+5])[len(X[j:j+5])//2] for j in range(0,len(X),5)]
    pivot=select(med,len(med)//2,c);lo=[];eq=[];hi=[]
    for x in X:
        t=c.compare(x,pivot);(lo if t<0 else hi if t>0 else eq).append(x)
    if k<len(lo):return select(lo,k,c)
    if k<len(lo)+len(eq):return eq[k-len(lo)]
    return select(hi,k-len(lo)-len(eq),c)
def tailored(a,b,i):
    c=Cmp(a,b);X=[(0,j) for j in range(len(a))]
    med=select(X,len(X)//2,c)
    tail=c.sort([x for x in X if c.compare(x,med)!=0])
    l=0
    while l<len(tail):
        r=l+1
        while r<len(tail) and c.compare(tail[l],tail[r])==0:r+=1
        if r-l==i:
            for j in range(len(b)):
                if c.compare(tail[l],(1,j))==0:return (tail[l],(1,j)),c.n,False
            break
        l=r
    return cross(c,X+[(1,j) for j in range(len(b))]),c.n,True
def check_output(name,a,b,out):
    expected=bool(set(a)&set(b))
    check(name,(out is not None)==expected)
    if out is not None:
        x,y=out;check(name+"_actual_pair",x[0]==0 and y[0]==1 and a[x[1]]==b[y[1]])

for n in range(1,5):
    for m in range(1,5):
        for a in product(range(3),repeat=n):
            for b in product(range(3),repeat=m):
                res,count=universal(a,b,rng)
                check_output("universal_actual",a,b,res)
for n in range(8,160):
    k=int(n**(1/3))
    while (k+1)**3<=n:k+=1
    while k**3>n:k-=1
    A,B,top=make_layout(n,k)
    for j in range(k):
        a=list(A);b=[(j+1)*(n+1) if x==top[j] else x for x in B]
        rng.shuffle(a);rng.shuffle(b)
        res,count,fallback=tailored(a,b,j+1)
        check_output("tailored_actual",a,b,res)
        check("tailored_no_fallback_on_profile",not fallback)
        check("tailored_comparison_control",count<30*n)
        res,count=universal(a,b,rng)
        check_output("homogeneous_plant_universal_actual",a,b,res)
for n in range(2,30):
    for _ in range(30):
        a=[rng.randrange(15) for i in range(n)];b=[rng.randrange(15) for i in range(n)]
        res,count,_=tailored(a,b,rng.randrange(1,n+1))
        check_output("tailored_wrong_profile_actual",a,b,res)

print(json.dumps({"algorithm":"randomized comparison universal set intersection",
                  "checks":dict(sorted(checks.items())),"total_exact_checks":sum(checks.values()),
                  "scope":"integer/Fraction combinatorial counts and actual comparison controls, not timing"},indent=2,sort_keys=True))
