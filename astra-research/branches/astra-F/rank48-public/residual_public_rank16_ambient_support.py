#!/usr/bin/env python3
'''Exhaust all rational support-change parameters on the verified public rank16 curves.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,time,math
from residual_public_rank16_verify_rational_curves import trim,add,mul,div,gcd,lcm,quo,evaluate,ev,score
from residual_public_rank16_dyadic_curves import reciprocal
D=Path(__file__).resolve().parent

def divisors(a):
    z=[]
    for i in range(1,math.isqrt(a)+1):
        if a%i==0:z.append(i);z.append(a//i)
    return sorted(set(z))

def roots(P):
    if len(P)<=1:return set()
    v=set()
    while not P[0]:v.add(F(0));P=P[1:]
    if len(P)==1:return v
    if len(P)==2:return v|{-P[0]/P[1]}
    if len(P)==3:
        a,b,c=P;d=b*b-4*a*c
        if d<0:return v
        s=math.isqrt(d.numerator);t=math.isqrt(d.denominator)
        if s*s==d.numerator and t*t==d.denominator:
            h=F(s,t);return v|{(-b+h)/(2*c),(-b-h)/(2*c)}
        return v
    L=math.lcm(*(x.denominator for x in P));A=[int(x*L) for x in P];g=math.gcd(*A);A=[x//g for x in A];a,b=abs(A[0]),abs(A[-1]);assert a and b
    for p,q in product(divisors(a),divisors(b)):
        if math.gcd(p,q)!=1:continue
        for ss in (-1,1):
            x=F(ss*p,q)
            if not ev(P,x):v.add(x)
    return v

def ambient_curve(Z,E):
    F0=[]
    for t in Z:
        W=[]
        for f,H in zip(t,E):
            d=(F(1),)
            for a,b in f:d=lcm(d,b)
            L=[mul(a,quo(d,b)) for a,b in f];V=[]
            for row in H:
                x=()
                for i,z in enumerate(row):
                    if z:x=add(x,tuple(z*w for w in L[i]))
                g=gcd(x,d);V.append((quo(x,g),quo(d,g)))
            W.append(V)
        F0.append(W)
    return F0

def counts(Y,F0):
    X=F0+[(q,U) for q,U in Y]
    nA=sum(x!=0 for q,A in X for x in A[0]);nB=sum(x!=0 for q,A in X for x in A[1]);nC=sum(x!=0 for q,A in X for x in A[2]);
    assert all(any(A[2][k] for q,A in X) for k in range(16))
    return nA+nB+nC-2*len(X)-16,(nA-len(X),nB-len(X),nC-16)

def main():
    n='4x4x4_48_201';R=json.loads((D/(n+'_residual_8cube.json')).read_text());E=R['ambient_integer_embeddings'];F0=[('1',[[int(v) for v in f] for f in t]) for t in R['frozen_tensor_factorization']]
    U=json.loads((D/(n+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(n+'_public_rank16_verified_rational_curves_20.json')).read_text());H={}
    for t in U:H.setdefault(tuple(t['direction']),t)
    best=None;out=[]
    for v,z in H.items():
        Z=[[[tuple(tuple(map(F,p)) for p in R) for R in f] for f in U] for U in z['curves']];Z=ambient_curve(Z,E)
        base=evaluate(Z,F(0));C0=counts(base,F0);P={F(0),F(1),F(-1)}
        for t in Z:
            for f in t:
                for a,b in f:P|=roots(a)|roots(b)
        ans=[]
        for x in sorted(P)+[None]:
            if x is None:
                Y=evaluate([[[reciprocal(a,b) for a,b in f] for f in t] for t in Z],F(0));pa='infinity'
            else:Y=evaluate(Z,x);pa=str(x)
            if Y is None:continue
            sc=score(Y);c=counts(Y,F0);ans.append((c[0],sc,pa,c[1],Y))
        assert len(ans);w=min(ans,key=lambda p:(p[0],p[1]));y=min((x for x in ans if x[1][1:4]<=(16,2,32)),key=lambda p:(p[0],p[1]))
        print('direction',v,'rational events',len(P)+1,'finite',len(ans),'baseline',C0,'best raw',w[:4],'best no dyadic regression',y[:4],flush=True)
        out.append({'direction':v,'parameter':z.get('parameter'),'baseline':C0,'best_any':w,'best_without_dyadic_regression':y,'event_count':len(P)+1})
    (D/(n+'_public_rank16_rational_axis_ambient_support.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
