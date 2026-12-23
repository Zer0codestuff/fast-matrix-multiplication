#!/usr/bin/env python3
"""Exact finite raw-encoder replay and exact interval margins."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import json

# DB positions in conventional row-major quadrant coordinates.
tape=[
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,1,0,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,0,1,1)),
 ((0,0,0,1),(-1,0,1,0),(1,1,0,0)),
 ((1,1,0,0),(0,0,0,1),(-1,0,1,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
]
# The decoder row encoding is (11,21,12,22). Convert row outputs to row-major.
tape=[(a,b,(z[0],z[2],z[1],z[3])) for a,b,z in tape]
P=7
zero=(0,0,0,0)
def add(a,b):return tuple((x+y)%P for x,y in zip(a,b))
def times(a,c):return tuple((x*c)%P for x in a)
def mult(a,b):
    return tuple(sum(a[2*i+l]*b[2*l+j] for l in range(2))%P for i in range(2) for j in range(2))
def total(z):
    v=zero
    for a in z:v=add(v,a)
    return v
def axes(A):
    T=tuple(t for t,x in enumerate(tape) if any(x[2][o] for o in A))
    D=tuple(tuple(i for i in range(4) if any(tape[t][leg][i] for t in T)) for leg in range(2))
    nnz=tuple(sum(sum(x!=0 for x in tape[t][leg]) for t in T) for leg in range(2))
    return T,D,nnz
for I in ((0,),(1,),(2,),(3,),(0,1,2,3)):
    T,D,s=axes(I)
    expect=(4,3,7) if I in ((0,),(3,)) else (2,2,3) if len(I)==1 else (7,4,12)
    assert (len(T),len(D[0]),s[0])==(len(T),len(D[1]),s[1])==expect

def prefix(types,raws,A,B,tally):
    if not types:
        tally['products']+=1
        return {():mult(A[()],B[()])}
    T,D,_=raws[0]
    C={o:zero for o in product(*types)}
    child=[tuple(product(*(r[1][leg] for r in raws[1:]))) for leg in range(2)]
    for t in T:
        X=[]
        for leg,V in enumerate((A,B)):
            X.append({w:total(times(V[(z,)+w],tape[t][leg][z]) for z in D[leg] if tape[t][leg][z])
                      for w in child[leg]})
        Z=prefix(types[1:],raws[1:],*X,tally)
        for o in types[0]:
            coef=tape[t][2][o]
            if coef:
                for w,z in Z.items():C[(o,)+w]=add(C[(o,)+w],times(z,coef))
    return C

def index(w):
    # physical 2x2 quadrant label at each axis is row bit + col bit.
    i=j=0
    for x in w:i=2*i+(x//2);j=2*j+(x%2)
    return i,j

def tup(i,j,k):
    return tuple(2*((i>>s)&1)+((j>>s)&1) for s in reversed(range(k)))

from math import prod
def check(types,Pfx):
    K=len(types);rng=Random(62025+K)
    raw=[{w:tuple(rng.randrange(P) for l in range(4)) for w in product(range(4),repeat=K)}
         for leg in range(2)]
    stats=list(map(axes,types));Sfx=tuple(j for j in range(K) if j not in Pfx)
    out={}
    batch=list(product(*types))[::2]   # a proper, arbitrary assigned subset
    for w in batch:out[w]=zero
    tally={'products':0,'raw_reads_A':0,'raw_reads_B':0}
    for st in product(*(stats[j][0] for j in Sfx)):
        reads=[]
        for leg in range(2):
            V={}
            for pw in product(*(stats[j][1][leg] for j in Pfx)):
                terms=[]
                for sw in product(*(tuple(i for i,x in enumerate(tape[t][leg]) if x) for t in st)):
                    label=[None]*K
                    for j,v in zip(Pfx,pw):label[j]=v
                    for j,v in zip(Sfx,sw):label[j]=v
                    coef=prod(tape[t][leg][i] for t,i in zip(st,sw))
                    terms.append(times(raw[leg][tuple(label)],coef))
                    tally['raw_reads_A' if leg==0 else 'raw_reads_B']+=1
                V[pw]=total(terms)
            reads.append(V)
        Y=prefix([types[j] for j in Pfx],[stats[j] for j in Pfx],*reads,tally)
        for w in out:
            c=prod(tape[t][2][w[j]] for t,j in zip(st,Sfx))
            out[w]=add(out[w],times(Y[tuple(w[j] for j in Pfx)],c))
    for w,z in out.items():
        i,j=index(w)
        want=total(mult(raw[0][tup(i,l,K)],raw[1][tup(l,j,K)]) for l in range(1<<K))
        assert want==z,(types,Pfx,w,z,want)
    assert tally['products']==prod(len(x[0]) for x in stats)
    for leg in range(2):
        assert tally['raw_reads_A' if leg==0 else 'raw_reads_B']==prod(len(stats[i][1][leg]) for i in Pfx)*prod(stats[i][2][leg] for i in Sfx)
    return dict(types=types,prefix=Pfx,mat2_outputs_checked=len(batch),**tally)

checks=[]
for typ in [( (0,), (1,), (0,1,2,3)), ((3,),(0,),(0,1,2,3),(2,)), ((0,1,2,3),)*3]:
    for pref in [(),tuple(range(len(typ))),tuple(range(0,len(typ),2)),tuple(range(1,len(typ),2))]:
        checks.append(check(typ,pref))

# Interval arithmetic (rational). log via atanh expansion, exp via Taylor
# and a geometric domination of its absolute tail; endpoints are outward.
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def sub(a,b):return plus(a,neg(b))
def mul(a,b):
    v=[x*y for x in a for y in b];return (min(v),max(v))
def xt(x):
    x=Q(x);return (x,x)
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def enclose(a,den=10**30):
    p=a[0]*den;q=a[1]*den
    return Q(p.numerator//p.denominator,den),Q(-((-q.numerator)//q.denominator),den)
def ln(x,n=45):
    x=Q(x);z=(x-1)/(x+1);t=z
    a=Q(0)
    for k in range(n):
        a+=2*t/(2*k+1)
        t*=z*z
    e=2*abs(t)/(2*n+1)/(1-z*z)
    return enclose((a-e,a+e))
def exp_point(x,n=55):
    assert abs(x)<4
    a=t=Q(1)
    for k in range(1,n):t*=x/k;a+=t
    e=4*abs(t)/n/(1-Q(4,n+1))
    return enclose((a-e,a+e))
def exp_box(a):return exp_point(a[0])[0],exp_point(a[1])[1]
LN2=ln(2)
def L(x):return div(ln(x),LN2)
def h(x):
    return neg(plus(mul(xt(x),L(x)),mul(xt(1-x),L(1-x))))
def box_h(x):
    assert x[0]>Q(1,2)
    return h(x[1])[0],h(x[0])[1]
QL,QH=Q(1714036,10**6),Q(1714037,10**6)
qb=(QL,QH)
r4,r2=ln(Q(4,7)),ln(Q(2,7))
for q,dir in ((QL,1),(QH,-1)):
    a=plus(exp_box(mul(xt(q),r4)),exp_box(mul(xt(q),r2)))
    assert a[0]>Q(1,2) if dir==1 else a[1]<Q(1,2)
beta=div(xt(1),qb);pi=sub(xt(1),mul(xt(2),exp_box(mul(qb,r2))))
hh=plus(xt(1),box_h(pi))
assert Q(58,100)<beta[0]<beta[1]<Q(59,100)
assert Q(759,1000)<pi[0]<pi[1]<Q(77,100)
assert Q(177,100)<hh[0]<hh[1]<Q(180,100)
aH,aL,aF=L(Q(7,4)),L(Q(3,2)),L(Q(12,7))
c=sub(sub(aF,mul(pi,aH)),mul(sub(xt(1),pi),aL))
r=div(L(3),xt(2))
sigma_star=div(L(Q(5,3)),sub(r,div(c,hh)))
sigma_zero=mul(L(3),div(aH,L(Q(7,3))))
assert Q(944,1000)<sigma_star[0]<sigma_star[1]<Q(945,1000)
assert Q(1046,1000)<sigma_zero[0]<sigma_zero[1]<Q(1047,1000)
assert max(div(L(Q(7,3)),L(3))[1],aL[1],r[1])<Q(8,10)
assert mul(sigma_zero,div(pi,hh))[1]<Q(456,1000)
assert mul(sub(xt(1),beta),div(hh,pi))[1]<1
assert mul(sub(xt(1),beta),div(hh,sub(xt(1),pi)))[0]>3
assert plus(xt(3),L(Q(17,16)))[1]<Q(30875,10000)
assert L(12)[0]>Q(35849,10000)
assert Q(30875,10000)+Q(8,10)*Q(1047,1000)-Q(35849,10000)<Q(38,100)*Q(944,1000)

print(json.dumps(dict(cases=checks,finite_scopes_verified=True,
 sigma_star=[float(x) for x in sigma_star],
 sigma_zero=[float(x) for x in sigma_zero],
 exact_rational_interval_checks=True),indent=2))
