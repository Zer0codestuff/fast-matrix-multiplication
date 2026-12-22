#!/usr/bin/env python3
"""Actual p-bit TwoSum/FMA replay. Finite matching fixture, not large affine rank replay."""
from fractions import Fraction as F
from random import Random
import json
from verify_masked_actual_rne_digital_torus import rn,p2,Z

def fma(a,b,c,p): return rn(a*b+c,p)
def twosum(a,b,p):
    h=rn(a+b,p); b0=rn(h-a,p); a0=rn(h-b0,p)
    l=rn(rn(a-a0,p)+rn(b-b0,p),p)
    assert h+l==a+b
    return h,l
def add(A,B,p):
    a,e=twosum(A[0],B[0],p)
    return a,rn(e+rn(A[1]+B[1],p),p)
def neg(A): return (-A[0],-A[1])
def sub(A,B,p): return add(A,neg(B),p)
def total(A,p):
    r=(Z,Z)
    for x in A: r=add(r,x,p)
    return r
def mul(A,B,p):
    a=rn(A[0]*B[0],p)
    e=fma(A[0],B[0],-a,p); assert a+e==A[0]*B[0]
    c=rn(rn(A[1]*B[0],p)+rn(A[0]*B[1],p),p)
    return a,rn(e+c,p)
def split(x,p,b):
    R=3*p2(b-1)
    h=rn(rn(R+x,p)-R,p)
    rel=rn(x-h,p)
    assert x==h+rel and h/p2(b+1-p)==round(h/p2(b+1-p))
    return h,rel
def grid_extract(A,p,b):
    R=3*p2(b-1)
    z,r=twosum(R,A[0],p)
    a=rn(z-R,p)
    v=rn(r+A[1],p)
    c=rn(rn(R+v,p)-R,p)
    return rn(a+c,p)
def bil2(x,y,p):
    z0=rn(rn(x[0]+x[1],p)*rn(y[0]+y[1],p),p)
    z1=rn(x[0]*y[1],p); z2=rn(x[1]*y[0],p)
    return rn(rn(z0-z1,p)-z2,p)
def correction(Ahl,Bhl,p,balance):
    l=p//2 if balance else 0
    return rn(sum(bil2([a[1]*p2(l),a[0]*p2(-l)], [b[0]*p2(-l),b[1]*p2(l)],p)
                  for a,b in zip(Ahl,Bhl)),p)

def run():
    rr=Random(31121); results={}
    for p in (12,16,24,32):
        u=p2(-p); bguard=6; stats=[0,0,0,0]; maxes=[Z,Z,Z]; count=0; ratio_excess=Z
        extracted_nonzero_low=0; helper_nonzero_low=0
        for rep in range(120):
            n=16
            def sample():
                return rn(F(rr.randrange(-2**(p+3),2**(p+3)+1),2**(p+3)),p)
            X=[[sample(),sample()] for _ in range(n)]; Y=[[sample(),sample()] for _ in range(n)]
            AX=[[split(x,p,bguard) for x in y] for y in X]; BY=[[split(x,p,bguard) for x in y] for y in Y]
            AH=[[(a[0],Z) for a in ar] for ar in AX]; BH=[[(a[0],Z) for a in ar] for ar in BY]
            U=total([x[0] for x in AH],p); V=total([y[0] for y in BH],p)
            Um=sum(x[0][0] for x in AH); Vm=sum(y[0][0] for y in BH)
            Shared=mul(U,V,p)
            for i,((a,c),(b,d)) in enumerate(zip(AH,BH)):
                S=sub(U,a,p); R=sub(V,b,p)
                A0=add(S,c,p); B0=sub(R,d,p)
                large_a=(a[0]*2**12,Z); large_b=(b[0]*2**12,Z)
                # Nominal identity wires create real low components and cancellation.
                A=sub(add(A0,large_a,p),large_a,p)
                B=sub(add(B0,large_b,p),large_b,p)
                ag=grid_extract(A,p,bguard); bg=grid_extract(B,p,bguard)
                assert ag==Um-a[0]+c[0] and bg==Vm-b[0]-d[0]
                extracted_nonzero_low+=int(bool(A[1]))+int(bool(B[1]))
                nuisance=total([mul(a,R,p),mul(S,b,p),neg(mul(c,R,p)),mul(S,d,p)],p)
                H=sub(Shared,nuisance,p)
                helper_nonzero_low+=int(bool(H[1]))
                HS=Um*Vm-(a[0]*(Vm-b[0])+(Um-a[0])*b[0]-c[0]*(Vm-b[0])+(Um-a[0])*d[0])
                assert HS-ag*bg==a[0]*b[0]+c[0]*d[0]
                main=fma(-ag,bg,H[0],p); split_main=rn(rn(-ag*bg,p)+H[0],p)
                cx=correction(AX[i],BY[i],p,True); cx_mut=correction(AX[i],BY[i],p,False)
                cx_exact=sum(x[0]*y[1]+x[1]*y[0] for x,y in zip(AX[i],BY[i]))
                expect=sum(x*y for x,y in zip(X[i],Y[i]))
                out=rn(main+rn(H[1]+cx,p),p)
                out_mut=rn(split_main+rn(H[1]+cx,p),p)
                ratio_excess=max(ratio_excess,(abs(out-expect)-2*u*abs(expect))/u**2)
                stats[0]+=int(out!=out_mut)
                stats[1]+=int(abs(out_mut-expect)>abs(out-expect))
                stats[2]+=int(cx_mut!=cx)
                stats[3]+=int(abs(cx_mut-cx_exact)>abs(cx-cx_exact))
                maxes[0]=max(maxes[0],abs(cx-cx_exact)/u**2)
                maxes[1]=max(maxes[1],abs(cx_mut-cx_exact)/u**2)
                maxes[2]=max(maxes[2],abs(H[0]+H[1]-HS)/u**2)
                count+=1
        results[p]=dict(outputs=count,grid_extract_nonzero_low=extracted_nonzero_low,helper_nonzero_low=helper_nonzero_low,
          unfused_changes=stats[0],unfused_error_increases=stats[1],unbalanced_changes=stats[2],
          unbalanced_error_increases=stats[3],balanced_cross_max_over_u_squared=str(maxes[0]),
          unbalanced_cross_max_over_u_squared=str(maxes[1]),pair_helper_max_over_u_squared=str(maxes[2]),
          positive_final_excess_over_2uT_scaled_u_squared=str(ratio_excess))
    assert all(r['balanced_cross_max_over_u_squared']!='0' for r in results.values())
    assert all(r['grid_extract_nonzero_low']>0 for r in results.values())
    assert all(r['unfused_error_increases']>0 and r['unbalanced_error_increases']>0 for r in results.values())
    print(json.dumps(results,indent=2))
if __name__=="__main__": run()
