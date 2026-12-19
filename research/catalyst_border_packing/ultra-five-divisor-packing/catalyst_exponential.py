#!/usr/bin/env python3
"""Replay sharp exponential-order catalyst scaling with fixed-form packets."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json

WIDTH=8


def poly_mul(A,B):
    C=defaultdict(int)
    for i,x in A.items():
        for j,y in B.items():C[i+j]+=x*y
    return {i:x for i,x in C.items()if x}


def polys(m):
    A={0:2*m,2:2*m}
    G={0:m,1:-(2*m-1),2:m}
    B=Counter({i:5*x for i,x in A.items()})
    B.update(poly_mul({-1:2,0:-5,1:2},G))
    assert dict(B)=={-1:2*m,0:m+2,1:14*m-5,2:m+2,3:2*m}
    assert sum(A.values())==4*m and sum(B.values())==20*m-1
    dim=lambda P,s:[sum(s*widths(i,0)[0]*x for i,x in P.items()),
                    sum(s*widths(i,0)[1]*x for i,x in P.items()),
                    sum(s*s*widths(i,0)[0]*widths(i,0)[1]*x for i,x in P.items())]
    assert dim(A,5)==[400*m,100*m,6400*m]
    assert dim(B,1)==[400*m,100*m,1280*m-64]
    return A,dict(B),G


def ceil(q):
    return -(-q.numerator//q.denominator)


def croot(n):
    k=isqrt(n)
    return k+int(k*k<n)


def arctan_interval(d,eps):
    g=F(1,d);x=g;S=F(0);count=0
    while True:
        S+=(-1)**count*x/(2*count+1)
        count+=1;x*=g*g
        nxt=(-1)**count*x/(2*count+1)
        if abs(nxt)<eps:return tuple(sorted((S,S+nxt)))


def pi_interval(eps):
    a,b=arctan_interval(5,eps/40)
    c,d=arctan_interval(239,eps/40)
    lo,hi=16*a-4*d,16*b-4*c
    assert 3<lo<hi<F(22,7) and hi-lo<eps
    return lo,hi


def sin_mid(x,eps):
    # All arguments reduce to [0,pi/2]; alternating tails decrease.
    z=x;S=x;j=0
    while True:
        j+=1;z*=-(x*x)/((2*j)*(2*j+1))
        if abs(z)<eps:return S+z/2
        S+=z


def catalyst(m):
    M=4096*m*m;eps=F(1,1000000*M)
    lo,hi=pi_interval(eps)
    N=2*ceil((hi*croot(m)+4)/2)
    assert N*N<=256*m
    pi=(lo+hi)/2
    K={j:ceil(M*sin_mid(pi*min(j+1,N-j-1)/N,eps)-F(1,2))for j in range(N-1)}
    assert min(K.values())>0 and max(K.values())<=M+1
    return K


def low_length(m):
    t=F(2*m-1,m);v,w=F(0),F(1);j=0
    while w>0:
        v,w=w,t*w-v;j+=1
    return j


def widths(k,D):
    b=F(WIDTH)*F(2)**k;c=F(WIDTH)*F(2)**(D-k)
    assert b.denominator==c.denominator==1
    return int(b),int(c)


def grouped(m,K):
    A,B,G=polys(m);D=max(K)
    Ak=poly_mul(A,K);Bk=poly_mul(B,K);X=poly_mul(G,K)
    assert all(0<=v<=Ak.get(i,0)for i,v in X.items())
    T=Counter()
    for i,a in Ak.items():
        x=X.get(i,0); assert 0<=x<=a
        T[i]+=5*(a-x);T[i-1]+=2*x;T[i+1]+=2*x
        b,c=widths(i,D); bm,cm=widths(i-1,D);bp,cp=widths(i+1,D)
        assert 2*bm+2*bp==5*b and 2*cm+2*cp==5*c
    assert +T==Bk
    return dict(m=m,resource_calls=sum(A.values()),target_calls=sum(B.values()),
                mandatory_positive_run_length=low_length(m),
                explicit_degree=D,catalyst_packets=sum(K.values()),
                catalyst_u=sum(x*2**j for j,x in K.items()),
                catalyst_v=sum(x*2**(D-j)for j,x in K.items()),
                maximum_K=max(K.values()))


def literal(m,K):
    A,B,G=polys(m);D=max(K);X=poly_mul(G,K)
    catalysts=[j for j,n in K.items()for _ in range(n)]
    tar=[i for i,n in B.items()for _ in range(n)]
    avail=defaultdict(list)
    for (t,i),(h,j) in product(enumerate(tar),enumerate(catalysts)):
        avail[i+j].append((t,h))
    seen=Counter()
    remain=dict(X)
    for i,a in A.items():
        for _,j in product(range(a),catalysts):
            k=i+j
            if remain.get(k,0):
                remain[k]-=1;slots=[k-1]*2+[k+1]*2
            else:
                slots=[k]*5
            ownerA=[];ownerB=[]
            for l in slots:
                t,h=avail[l].pop();v,w=widths(tar[t],0)
                V=2**catalysts[h];W=2**(D-catalysts[h])
                ownerA.extend((t,h,z,i0)for z,i0 in product(range(v),range(V)))
                ownerB.extend((t,h,z,i0)for z,i0 in product(range(w),range(W)))
            assert tuple(map(len,(ownerA,ownerB)))==tuple(5*s for s in widths(k,D))
            for (t,h,i0,j0),(tt,hh,k0,l0) in product(ownerA,ownerB):
                if (t,h)!=(tt,hh):continue
                seen[(((t,0,i0),(h,0,j0)),((t,i0,k0),(h,j0,l0)),((t,k0,0),(h,l0,0)))]+=1
    assert not any(avail.values()) and not any(remain.values())
    want=Counter()
    for (t,i),(h,j) in product(enumerate(tar),enumerate(catalysts)):
        v,w=widths(i,0);V=2**j;W=2**(D-j)
        for i0,j0,k0,l0 in product(range(v),range(V),range(w),range(W)):
            want[(((t,0,i0),(h,0,j0)),((t,i0,k0),(h,j0,l0)),((t,k0,0),(h,l0,0)))]+=1
    assert want==seen and max(seen.values())==1
    return len(want)


def rounding_checks():
    checks=0
    for m in (1,2,7):
        A,B,_=polys(m)
        delta={i:F(WIDTH)*F(2)**(-i)*(B.get(i,0)-5*A.get(i,0))for i in B.keys()|A.keys()}
        for p,q in product(range(1,12),range(1,8)):
            r=F(p,q);j=0
            while F(4)**j>r:j-=1
            while F(4)**(j+1)<=r:j+=1
            u,v=F(4)**j,F(4)**(j+1)
            w=(v-r)/(v-u)
            for k in range(-4,7):
                t=F(4)**k
                H=lambda s:sum(d*max(F(0),F(4)**i*s-t)for i,d in delta.items())
                assert H(r)==w*H(u)+(1-w)*H(v)
                checks+=1
    return checks


def run():
    many=[]
    for m in (1,2,3,7,10,30,100,300,1000,10000):
        K=catalyst(m); data=grouped(m,K)
        assert data["mandatory_positive_run_length"]<=len(K)
        many.append(data)
    literal_results=[(1,literal(1,{0:1,1:1})),(2,literal(2,{0:1,1:2,2:2,3:1}))]
    assert literal_results==[(1,4864),(2,119808)]
    return dict(sharp_construction=many,literal_traces=literal_results,
                source_variable_dimensions=["400*m","100*m","6400*m"],
                target_variable_dimensions=["400*m","100*m","1280*m-64"],
                arbitrary_ratio_rounding_checks=rounding_checks())
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
