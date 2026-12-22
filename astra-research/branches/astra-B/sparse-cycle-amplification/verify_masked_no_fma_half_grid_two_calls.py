#!/usr/bin/env python3
"""Actual unfused p-bit half-grid algorithm, fixed affine matching replay."""
from fractions import Fraction as F
from random import Random
import json
from verify_masked_actual_rne_digital_torus import rn,p2,Z
from verify_masked_fma_stable_two_calls import twosum,add,sub,neg,total,bil2

def split(x,p,b):
    e=p-1+b-p//2; R=3*p2(e-1)
    g=p2(b-p//2); h=rn(rn(R+x,p)-R,p)
    l=rn(x-h,p)
    assert h+l==x and h/g==round(h/g)
    return h,l
def extract(A,p,b):
    e=p-1+b-p//2; R=3*p2(e-1)
    zz,r=twosum(R,A[0],p)
    anchor=rn(zz-R,p); small=rn(r+A[1],p)
    corr=rn(rn(R+small,p)-R,p)
    return rn(anchor+corr,p)
def dekker_split(a,p):
    c=rn((p2((p+1)//2)+1)*a,p); t=rn(c-a,p)
    h=rn(c-t,p); l=rn(a-h,p); assert h+l==a
    return h,l
def dekker_two_prod(a,b,p):
    x=rn(a*b,p); ah,al=dekker_split(a,p); bh,bl=dekker_split(b,p)
    k=rn(x-rn(ah*bh,p),p)
    k=rn(k-rn(al*bh,p),p); k=rn(k-rn(ah*bl,p),p)
    y=rn(rn(al*bl,p)-k,p); assert x+y==a*b
    return x,y
def exactprod(a,b,p):
    z=rn(a*b,p); assert z==a*b
    return z,Z
def cross(A,B,X,p,balance,exclude_low_low=False):
    l=p//4 if balance else 0
    return rn(sum(bil2([a[1]*p2(l),(a[0] if exclude_low_low else x)*p2(-l)], 
                       [b[0]*p2(-l),b[1]*p2(l)],p) for a,b,x in zip(A,B,X)),p)

def run():
    rr=Random(929898); stats={}
    for p in (16,20,28,40):
        bguard=7; u=p2(-p); us=p2(-3*p//2)
        max_bal=Z; max_bare=Z; maxex=Z; low_mut=0; bal_mut=0; count=0; dd_tests=0
        for rep in range(120):
            n=16
            def sample():
                return rn(F(rr.randrange(-2**(p+3),2**(p+3)+1),2**(p+3)),p)
            X=[[sample(),sample()] for _ in range(n)]; Y=[[sample(),sample()] for _ in range(n)]
            A=[[split(x,p,bguard) for x in word] for word in X]; B=[[split(y,p,bguard) for y in word] for word in Y]
            a,b=[t[0][0] for t in A],[t[0][0] for t in B]
            Ue=sum(a); Ve=sum(b)
            U0=total([(t,Z) for t in a],p); V0=total([(t,Z) for t in b],p)
            U=extract(U0,p,bguard); V=extract(V0,p,bguard)
            assert U==Ue and V==Ve
            Shared=exactprod(U,V,p)
            for i in range(n):
                ci,di=A[i][1][0],B[i][1][0]
                S=extract(sub(U0,(a[i],Z),p),p,bguard)
                R=extract(sub(V0,(b[i],Z),p),p,bguard)
                ag=extract(add((S,Z),(ci,Z),p),p,bguard)
                bg=extract(sub((R,Z),(di,Z),p),p,bguard)
                assert ag==U-a[i]+ci and bg==V-b[i]-di
                nuisance=total([exactprod(a[i],R,p),exactprod(S,b[i],p),
                                neg(exactprod(ci,R,p)),exactprod(S,di,p)],p)
                H=sub(sub(Shared,nuisance,p),exactprod(ag,bg,p),p)
                assert sum(H)==a[i]*b[i]+ci*di
                cx=cross(A[i],B[i],X[i],p,True)
                cb=cross(A[i],B[i],X[i],p,False)
                cc=cross(A[i],B[i],X[i],p,True,True)
                corr_exact=sum(x[1]*y[0]+orig*y[1] for x,y,orig in zip(A[i],B[i],X[i]))
                T=sum(a*b for a,b in zip(X[i],Y[i])); assert sum(H)+corr_exact==T
                out=rn(H[0]+rn(H[1]+cx,p),p)
                max_bal=max(max_bal,abs(cx-corr_exact)/us)
                max_bare=max(max_bare,abs(cb-corr_exact)/us)
                maxex=max(maxex,(abs(out-T)-u*abs(T))/us)
                low_mut+=int(abs(cc-corr_exact)>abs(cx-corr_exact)); bal_mut+=int(abs(cb-corr_exact)>abs(cx-corr_exact))
                dekker_two_prod(X[i][0],Y[i][1],p); dd_tests+=1; count+=1
        stats[p]={"exact_outputs":count,"Dekker_EFT_controls":dd_tests,"max_balanced_cross_err_over_u3_2":str(max_bal),
                  "max_unbalanced_cross_err_over_u3_2":str(max_bare),"excess_over_u_abs_truth_scaled_u3_2":str(maxex),
                  "omitted_low_low_error_increases":low_mut,"unbalanced_error_increases":bal_mut}
    assert all(r["omitted_low_low_error_increases"]>100 and r["unbalanced_error_increases"]>100 for r in stats.values())
    print(json.dumps(stats,indent=2))
if __name__=="__main__":run()
