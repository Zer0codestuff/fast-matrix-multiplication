#!/usr/bin/env python3
"""Exact finite same-p interval/fallback replay, no hardware timing claim."""
from fractions import Fraction as F
from random import Random
import json
from verify_masked_actual_rne_digital_torus import rn,p2,exponent,Z
from verify_masked_fma_stable_two_calls import twosum,bil2

def comp(a,b,c,p):
    h,l=twosum(a,b,p)
    return (h>c)-(h<c) if h!=c else (l>0)-(l<0)

def certify(h,l,eps,p):
    if not h: return False
    e=exponent(h); S=p2(e+1-p)
    down_same=S/2 if abs(h)==p2(e) else S
    up_same=S
    down,up=(down_same,up_same) if h>0 else (up_same,down_same)
    return comp(l,-eps,-down/2,p)>0 and comp(l,eps,up/2,p)<0

def exact_dot(x,y,p):
    m=max(z.denominator for z in x+y)
    num=sum(int(a*m)*int(b*m) for a,b in zip(x,y))
    return rn(F(num,m*m),p)

def run():
    rr=Random(62027); results={}
    for p in (44,48,56,64,80):
        b=11; u=p2(-p); eps=p2(23-3*p//2)
        R=3*p2((p+1)//2+b-2); C=p2(p//4)
        match_fallback=0; cnt=0; naive_wrong=0
        for rep in range(120):
            def draw():
                return rn(F(rr.randrange(-2**(p+3),2**(p+3)+1),2**(p+3)),p)
            def split(x):
                a=rn(rn(R+x,p)-R,p)
                l=rn(x-a,p)
                assert a+l==x
                return a,l
            X=[[draw(),draw()] for _ in range(16)]; Y=[[draw(),draw()] for _ in range(16)]
            A=[[split(k) for k in t] for t in X]
            B=[[split(k) for k in t] for t in Y]
            a,bv=[t[0][0] for t in A],[t[0][0] for t in B]
            def sum_rn(seq):
                t=Z
                for r in seq: t=rn(t+r,p)
                return t
            U=sum_rn(a); V=sum_rn(bv); sh=rn(U*V,p)
            for i in range(len(a)):
                S=rn(U-a[i],p); W=rn(V-bv[i],p)
                c,d=A[i][1][0],B[i][1][0]
                ag=rn(S+c,p); bg=rn(W-d,p)
                coarse=rn(sh-sum_rn([rn(a[i]*W,p),rn(S*bv[i],p),-rn(c*W,p),
                                      rn(S*d,p),rn(ag*bg,p)]),p)
                assert coarse==a[i]*bv[i]+c*d
                cx=sum_rn([bil2([a[1]*C,x/C],[b[0]/C,b[1]*C],p) for a,b,x in zip(A[i],B[i],X[i])])
                h,l=twosum(coarse,cx,p)
                truth=sum(x*y for x,y in zip(X[i],Y[i]))
                assert abs(h+l-truth)<=eps
                rne=rn(truth,p)
                naive_wrong+=int(h!=rne)
                if certify(h,l,eps,p):
                    assert h==rne
                else:
                    fallback=exact_dot(X[i],Y[i],p)
                    assert fallback==rne; match_fallback+=1
                cnt+=1
        # Exact boundary and signed neighborhoods cannot be falsely certified.
        syn=0
        for h in (F(1),-F(1),F(2),-F(2),Z):
            if h:
                e=exponent(h); g=p2(e+1-p)
                down,up=(g/2,g) if h>0 else (g,g/2)
                for l in (-down/2,up/2):
                    assert not certify(h,l,eps,p); syn+=1
            else:
                assert not certify(Z,Z,eps,p); syn+=1
        results[p]=dict(outputs=cnt,certified=cnt-match_fallback,fallbacks=match_fallback,
                        wrong_without_check=naive_wrong,synthetic_boundary_controls=syn)
    assert results[44]['fallbacks'] > results[64]['fallbacks']
    print(json.dumps(results,indent=2))
if __name__=="__main__":run()
