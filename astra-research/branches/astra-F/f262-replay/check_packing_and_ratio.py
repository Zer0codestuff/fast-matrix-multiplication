#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools,json

def mul(a,b):
    v=0
    while b:
        j=(b&-b).bit_length()-1
        v^=a<<j
        b&=b-1
    return v

def rem(a,f):
    while a.bit_length()>=f.bit_length(): a^=f<<(a.bit_length()-f.bit_length())
    return a

def gcd(a,b):
    while b: a,b=b,rem(a,b)
    return a

def rank(rows):
    basis={}
    for x in rows:
        while x:
            p=x.bit_length()-1
            if p not in basis: basis[p]=x; break
            x^=basis[p]
    return len(basis)

def sym_tape(d,f):
    t=[]
    for i in range(d):
        w=1<<(2*i)
        for j in range(d):
            if j!=i: w^=1<<(i+j)
        t.append((1<<i,1<<i,rem(w,f)))
    for i in range(d):
        for j in range(i):
            u=(1<<i)^(1<<j)
            t.append((u,u,rem(1<<(i+j),f)))
    return t

def eval(t,x,y):
    z=0
    for a,b,w in t:
        if ((a&x).bit_count() & (b&y).bit_count() & 1): z^=w
    return z

count=0
fixtures=[]
for d,f in [(1,3),(2,7),(3,11),(4,19),(5,37)]:
    t=sym_tape(d,f); r=len(t)
    for x in range(1<<d):
        for y in range(1<<d): assert eval(t,x,y)==rem(mul(x,y),f)
    bound=2*d if d>=3 else 2*d-1
    mins=9*r
    for U in range(1<<r):
        rk1=rank(t[j][0] for j in range(r) if U>>j&1)
        rk2=rank(t[j][1] for j in range(r) if U>>j&1)
        mins=min(mins,r-U.bit_count()+rk1+rk2)
        count+=1
    assert mins>=bound
    fixtures.append(dict(d=d,products=r,union_rank=mins,claimed_min=bound))

# Mixed exact fixture: A=F2 scalar, E=F8. Force nontrivial graphs on BOTH
# inputs when deleting the two bank bases. Coordinates E low, A high.
d=3; f=11; hi=1<<d
t=[(hi,hi,hi)]
for i,(u,v,w) in enumerate(sym_tape(d,f)):
    if i in (0,1):
        wp=hi^w
        t.extend([(u^hi,v^hi,wp),(u,hi,wp),(hi,v,wp),(hi,hi,wp),(u,v,hi)])
    else: t.append((u,v,w))
for x in range(2*hi):
    for y in range(2*hi):
        assert eval(t,x,y)==(rem(mul(x%hi,y%hi),f) ^ (hi if x&y&hi else 0))
bases1=[c for c in itertools.combinations(range(len(t)),d) if rank(t[j][0]%hi for j in c)==d]
bases2=[c for c in itertools.combinations(range(len(t)),d) if rank(t[j][1]%hi for j in c)==d]
def graph(c,axis):
    return next(x for x in range(hi,2*hi) if all((t[j][axis]&x).bit_count()%2==0 for j in c))
mixed=0
for L in bases1:
    x=graph(L,0)
    if x==hi: continue
    for R in bases2:
        if set(L)&set(R): continue
        y=graph(R,1)
        if y==hi: continue
        mixed+=1
        keep=[t[j] for j in range(len(t)) if j not in L and j not in R]
        assert eval(keep,x,y)&hi
assert mixed>0

# Primarity and the projected Frobenius order for all 101^k, via Bernoulli lifts.
ell=101
assert all(ell%p for p in range(2,11))
assert pow(2,50,ell)==100 and pow(2,20,ell)==95
assert pow(2,100,ell**2)==9293!=1
u=Q(491,10_000); delta=Q(25,88)
assert delta*(1-delta)>(Q(1,2)-u)**2
assert 10_000**20<491**20*2**87
assert Q(56,81)>Q(20,29)
H=u*Q(87,20)+(u-u*u/2)*Q(29,20)
assert H<delta and Q(2)+(Q(88,25)-2)*Q(100,101)==Q(354,101)

# Independent endpoint determinant and irreducibility for the first 101-fold.
a,b=1,3
for _ in range(1,50): a,b=b,(b<<1)^a
z=2
for i in range(1,51):
    z=rem(mul(z,z),b)
    if i in (10,25): assert gcd(z^2,b)==1
assert z==2
print(json.dumps(dict(status='PASS',fixture_fields=fixtures,subset_variable_checks=count,
                      mixed_nontrivial_graph_pairings=mixed,first_101_degree=50,
                      lambda_entropy_upper=str(H),mrrw_slack=str(delta-H),
                      ratio_family=str(Q(354,101))),indent=2))
