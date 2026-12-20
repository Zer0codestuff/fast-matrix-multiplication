#!/usr/bin/env python3
"""Read-only independent interval and partition replay for the neighboring fork study."""
from pathlib import Path
from fractions import Fraction as Q
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING
from collections import Counter
import gzip,hashlib,json,sys,math

LO=Context(prec=75,rounding=ROUND_FLOOR);HI=Context(prec=75,rounding=ROUND_CEILING)
def point(q):
    q=Q(q);a=D(q.numerator);b=D(q.denominator)
    return LO.divide(a,b),HI.divide(a,b)
def plus(a,b):return LO.add(a[0],b[0]),HI.add(a[1],b[1])
def minus(a,b):return LO.subtract(a[0],b[1]),HI.subtract(a[1],b[0])
def times(a,b):
    return min(LO.multiply(x,y)for x in a for y in b),max(HI.multiply(x,y)for x in a for y in b)
def recip(a):
    assert a[0]>0
    return LO.divide(D(1),a[1]),HI.divide(D(1),a[0])
def powi(x,u):
    p=point(x);a=(LO.next_minus(LO.ln(p[0])),HI.next_plus(HI.ln(p[1])))
    c=times(a,u)
    return LO.next_minus(LO.exp(c[0])),HI.next_plus(HI.exp(c[1]))
def sums(Z):
    K=point(0)
    for x in Z:K=plus(K,x)
    return K

def canon(A):
    A=tuple(sorted(A));g=math.gcd(*(a for i,a in A))
    if A[0][1]<0:g=-g
    return tuple((i,a//g)for i,a in A),g

def parse(f):
    A=[]
    with gzip.open(f,'rt')as r:
        h,n,m,k,s=r.readline().split();assert h=='FMMQ1' and n==m==k=='34' and s=='16967'
        for line in r:
            S=iter(map(int,line.split()));w=Q(next(S),next(S));U=[]
            for _ in range(3):
                l=next(S);R=tuple((next(S),next(S))for _ in range(l))
                assert len(set(i for i,v in R))==l and all(0<=i<34*34 and v for i,v in R)
                V,g=canon(R);U.append(V);w*=g
            assert next(S,None)is None and w.denominator==1 and w!=0
            A.append(U)
    assert len(A)==16967
    return A

def check_partition(T,J):
    P=set();C=Counter()
    for i,L in J:
        assert 0<=i<3 and len(L)in (2,33) and len(set(L))==len(L)
        assert not P.intersection(L)
        P.update(L);first=T[L[0]][i];assert all(T[j][i]==first for j in L)
        C[i,len(L)]+=1
    assert min(P)>=0 and max(P)<len(T)
    return len(T)-len(P),C

def profile(unused,rows,u):
    return sums([point(unused),*(times(point(v),powi(k,u))for (i,k),v in rows.items())])

def signs(unused,rows,e):
    return [minus(profile(unused,rows,point(Q(x)/3)),powi(34,point(x)))for x in e]
def serialize(a):return [str(x)for x in a]

if __name__=='__main__':
    A=Path(sys.argv[1]);J=[json.loads((A/f).read_text())for f in
                           ('lita-fork-drift34-tape.json','lita-fork-symmetric-harmonic34-tape.json')]
    assert J[0]['source']==J[1]['source']
    src=A/J[0]['source'];assert hashlib.sha256(src.read_bytes()).hexdigest()==J[0]['source_sha256']==J[1]['source_sha256']
    T=parse(src)
    u,X=check_partition(T,J[0]['tape']);v,Y=check_partition(T,J[1]['tape'])
    assert u==15104 and dict(X)=={(0,2):347,(1,2):288,(2,2):247,(0,33):1,(1,33):1,(2,33):1}
    assert v==15092 and all(Y[i,2]==296 and Y[i,33]==1 for i in range(3)) and len(Y)==6
    E=J[0]['e'];Q0=signs(u,X,E);assert Q0[0][0]>0 and Q0[1][1]<0
    Es=J[1]['pressure_e'];Q1=signs(v,Y,Es);assert Q1[0][0]>0 and Q1[1][1]<0
    e0,e1=map(Q,E);h0,h1=map(Q,J[1]['separate_exponent']);eps=Q(J[0]['eps']);kap=Q(J[0]['kappa'])
    T0=(point(e0/3-eps)[0],point(e1/3-eps)[1]);P0=recip(powi(34,times(point(3),T0)))
    W=times(P0,profile(u,X,T0));assert W[0]>1
    G=[]
    for i,j in ((0,1),(1,2),(0,2)):
        S=[point(u)]
        for (h,k),c in X.items():
            t=plus(T0,point(kap*((h==j)-(h==i))))
            S.append(times(point(c),powi(k,t)))
        G.append(minus(times(P0,sums(S)),point(1)))
    margin=minus(point(0),plus(G[2],(D(0),max(0,G[0][1],G[1][1]))))[0]
    assert margin>D('0.000023')
    assert Q(2,3)<e0/3-eps and 2*(1-e0/3+eps)<kap
    K=[]
    for r in (h0,h1):
        a=r-2
        value=sums([point(v+296*4+66),times(point(296),powi(2,point(a))),powi(33,point(a))])
        K.append(minus(value,powi(34,point(r))))
    assert K[0][0]>0 and K[1][1]<0
    periodic=[]
    EB=(Q("2.7599525693"),Q("2.7599525695"))
    for z in EB:
        a=point(z-2);G0=point(1)
        for i in range(3):
            M=point(len(T))
            for l in (2,33):M=plus(M,times(point(X[i,l]),minus(powi(l,a),point(l))))
            G0=times(G0,M)
        periodic.append(minus(G0,powi(34,point(3*z))))
    assert periodic[0][0]>0 and periodic[1][1]<0
    print(json.dumps(dict(records=len(T),source_sha256=J[0]['source_sha256'],drift_partition=[[i,k,c]for (i,k),c in sorted(X.items())],
                          symmetric_partition=[[i,k,c]for(i,k),c in sorted(Y.items())],drift_singletons=u,symmetric_singletons=v,
                          drift_root_signs=list(map(serialize,Q0)),symmetric_pressure_signs=list(map(serialize,Q1)),
                          tilt=serialize(W),forward_drift_bounds=list(map(serialize,G)),strict_margin_lower=str(margin),
                          harmonic_signs=list(map(serialize,K)),periodic_exponent_bracket=list(map(str,EB)),periodic_signs=list(map(serialize,periodic))),sort_keys=True))
