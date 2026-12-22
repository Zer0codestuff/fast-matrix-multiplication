#!/usr/bin/env python3
from itertools import product
from random import Random
from collections import defaultdict, Counter
import json

def power_fold(p,h,w):
    base=[]
    for a,b,x,l in product(range(p),range(p),range(p),range(w)):
        base.append(((a,b,l),(x,(b+a*x)%p,l),(a,b,x)))
    def fuse(v):
        return tuple(j[0] for j in v),tuple(j[1] for j in v),tuple(j[2] for j in v)
    lifted=set()
    for terms in product(base,repeat=h):
        u,v,o=zip(*terms)
        lifted.add((fuse(u),fuse(v),fuse(o)))
    V=list(product(range(p),repeat=h));lanes=list(product(range(w),repeat=h))
    direct=set()
    for a,b,x,l in product(V,V,V,lanes):
        y=tuple((bb+aa*xx)%p for aa,bb,xx in zip(a,b,x))
        direct.add(((a,b,l),(x,y,l),(a,b,x)))
    assert lifted==direct
    assert len(lifted)==p**(3*h)*w**h
    assert all(r[2]==c[2] for r,c,_ in lifted)
    assert len({out for _,_,out in direct})==p**(3*h)
    # Negative control: reverse only the order of the B lane digits, not A's.
    wrong={(a,(bb[0],bb[1],bb[2][::-1]),o) for a,bb,o in direct}
    assert wrong!=direct
    assert len(wrong-direct)>0
    return dict(p=p,h=h,width=w**h,physical_terms=len(direct),wrong_lane_terms=len(wrong-direct))

p=3;w=4
V=list(product(range(p),repeat=2))
s=(1,2);r=(2,1);u=tuple(a*b%p for a,b in zip(s,r))
def van(a,b):return tuple((x+y)%p for x,y in zip(a,b))
def vsu(a,b):return tuple((x-y)%p for x,y in zip(a,b))
def vmul(a,b):return tuple(x*y%p for x,y in zip(a,b))
def Mmul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def Madd(x,y,t=1):return tuple(a+t*b for a,b in zip(x,y))
def z():return (0,0,0,0)
def msum(v):
    c=z()
    for x in v:c=Madd(c,x)
    return c
def linear_product(X,Y):
    d=defaultdict(int)
    for x,u in X.items():
        for y,v in Y.items():d[x,y]+=u*v
    return {k:v for k,v in d.items() if v}
RNG=Random(46935)
def bank_tape():
    lane_tuples=list(product(range(2),repeat=2))
    matching_count=0;offset_checks=0;symbolic_count=0;order_negative=0;drop_mixed_negative=0
    done=set();uses=Counter();bank={};A={};B={}
    private_paid=0
    def val(side,k):
        table=A if side==0 else B
        if k not in table:table[k]=tuple(RNG.randint(-4,4) for _ in range(4))
        return table[k]
    def paid(X,Y):
        xa=msum(Madd(z(),val(0,k),c) for k,c in X.items())
        yb=msum(Madd(z(),val(1,k),c) for k,c in Y.items())
        return Mmul(xa,yb)
    def Xkey(i,l):return (rows[i],lanes[l])
    def Ykey(i,l):return (cols[i],lanes[l])
    for delta,beta in product(V,V):
        data=[]
        for v in V:
            a=vmul(s,v);x=van(delta,vmul(r,v))
            h=tuple((-2*vv*vv*uu)%p for vv,uu in zip(v,u))
            b=van(vsu(beta,vmul(vmul(s,delta),v)),h)
            y=van(b,vmul(a,x))
            data.append((a,b,x,y,v))
        rows=[(a,b) for a,b,x,y,v in data]
        cols=[(x,y) for a,b,x,y,v in data]
        assert len(set(rows))==len(set(cols))==9
        lanes=lane_tuples[:];RNG.shuffle(lanes)
        rs=V[:];RNG.shuffle(rs)
        ev=[[(a*l+b)%p for l in range(w-1)] for a,b in rs]
        matching_count+=1
        for i,j in product(range(9),repeat=2):
            a,b=rows[i];x,y=cols[j]
            lam=vsu(data[j][4],data[i][4])
            expected=tuple((2*uu*v*v)%p for uu,v in zip(u,lam))
            assert vsu(vsu(y,b),vmul(a,x))==expected
            offset_checks+=1
        fixed={}
        for l,g in product(range(w-1),range(p)):
            X={Xkey(j,l):1 for j in range(9) if ev[j][l]==g}
            Y={Ykey(j,l):1 for j in range(9) if ev[j][l]==g}
            fixed[l,g]=(linear_product(X,Y),paid(X,Y))
            private_paid+=1
        for i in range(9):
            ao,bo=rows[i];xo,yo=cols[i];out=(ao,bo,xo)
            assert out not in done and yo==van(bo,vmul(ao,xo))
            done.add(out)
            X={Xkey(i,w-1):1};Y={Ykey(i,w-1):-1}
            for j in range(9):
                if i==j:continue
                l=[l for l in range(w-1) if ev[j][l]==ev[i][l]]
                assert len(l)<=1
                if l:X[Xkey(j,l[0])]=Y[Ykey(j,l[0])]=1
            L=linear_product(X,Y);M=Madd(z(),paid(X,Y),-1)
            private_paid+=1
            d=defaultdict(int,L)
            for x in d:d[x]=-d[x]
            for l in range(w-1):
                terms,g=fixed[l,ev[i][l]]
                M=Madd(M,g)
                for x,c in terms.items():d[x]+=c
            desired={(Xkey(i,l),Ykey(i,l)):1 for l in range(w)}
            for x,c in desired.items():
                assert d[x]==c
                d[x]-=c
            Md=Mr=Mz=M
            for key,err in d.items():
                if not err:continue
                assert err in (-1,1)
                j1=rows.index(key[0][0]);j2=cols.index(key[1][0])
                assert j1!=j2
                if key not in bank:
                    bank[key]=Mmul(val(0,key[0]),val(1,key[1]))
                uses[key]+=1;symbolic_count+=1
                Md=Madd(Md,bank[key],-err)
                Mr=Madd(Mr,Mmul(val(1,key[1]),val(0,key[0])),-err)
                if key[0][1]==key[1][1]:Mz=Madd(Mz,bank[key],-err)
            correct=msum(Mmul(val(0,Xkey(i,l)),val(1,Ykey(i,l))) for l in range(w))
            assert Md==correct
            order_negative+=Mr!=correct
            drop_mixed_negative+=Mz!=correct
    assert done==set(product(V,V,V))
    assert private_paid==matching_count*(9+(w-1)*3)
    assert len(bank)<sum(uses.values())
    assert order_negative and drop_mixed_negative
    onmask_bank=sum(cx[1]==van(ax[1],vmul(ax[0],cx[0])) for ((ax,ell),(cx,f)) in bank)
    return dict(p=p,H=2,w=w,matchings=matching_count,checked_offsets=offset_checks,physical_outputs=len(done),matching_gates=private_paid,bank_uses=sum(uses.values()),literal_bank_keys=len(bank),repeated_keys=sum(i>1 for i in uses.values()),onmask_cross_bank_keys=onmask_bank,reversed_order_failures=order_negative,missing_mixed_failures=drop_mixed_negative)

print(json.dumps(dict(status='PASS',power_identity=[power_fold(2,2,2),power_fold(2,3,2),power_fold(3,2,2)],full_noncommutative=bank_tape()),indent=2))
