#!/usr/bin/env python3
"""Literal deterministic binary RN checker. Fractions implement exact ties-even."""
from fractions import Fraction as F
from collections import Counter
import json
C=Counter()

def p2(e): return F(2**e) if e>=0 else F(1,2**(-e))
def flog(x):
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<p2(e):e-=1
    assert p2(e)<=x<p2(e+1)
    return e
def rn(x,p):
    if not x:return F(0)
    if x<0:return -rn(-x,p)
    h=p2(flog(x)-p+1);q=x/h
    k,r=divmod(q.numerator,q.denominator)
    if 2*r>q.denominator or (2*r==q.denominator and k%2):k+=1
    y=k*h
    assert abs(y-x)<=p2(-p)*x
    return y
def ns(v):return sum(x*x for x in v)
def maxabs(v):return max(map(abs,v),default=F(0))
def dot(v,w,p):
    t=F(0)
    for a,b in zip(v,w):
        t=rn(t+rn(a*b,p),p)
    return t
def sparse_mv(rows,x,p):
    # Dense sequential zero products/adds are EXACT zero/no-change.
    # Skipping them is bit-identical, and nonzeros preserve column order.
    y=[]
    for row in rows:
        t=F(0)
        for j,a in row:
            t=rn(t+rn(a*x[j],p),p)
        y.append(t)
    return y
def exact_mv(rows,x):
    return [sum(a*x[j] for j,a in row) for row in rows]
def axpy(x,a,y,p):
    return [rn(v+rn(a*w,p),p) for v,w in zip(x,y)]
def delta_select(n,p):
    a=F(3,2);u=p2(-p)
    Z=a**(n-2)*u
    e=flog(Z)//(n-1)
    s=(32*n-1).bit_length()+1
    g=p2(e-s)
    lo,hi=2**s,2**(s+1)
    while lo<hi:
        mid=(lo+hi)//2
        if (mid*g)**(n-1)>=Z:hi=mid
        else:lo=mid+1
    d=lo*g
    assert d**(n-1)>=Z and (d-g)**(n-1)<Z
    h=Z/d**(n-1)
    assert F(31,32)<=h<=1
    assert d<=F(1,n*n)
    return d,h
def matrix(n,p,d):
    a=F(3,2);u=p2(-p);b=1-(3 if p%2==0 else 2)*u
    rows=[]
    for i in range(n):
        diag=a if i==0 else d+a*d*d if i==1 else 2*d
        row=[]
        if i:row.append((i-1,-a*d if i==1 else -d))
        row.append((i,diag))
        if i+1<n:row.append((i+1,-a*d if i==0 else -d))
        rows.append(row)
        assert all(rn(v,p)==v for _,v in row)
        assert sum(abs(v) for _,v in row)<=4
    assert rn(b,p)==b
    return rows,[b]+[F(0)]*(n-1)
def seed_check(p):
    u=p2(-p);a=F(3,2);b=1-(3 if p%2==0 else 2)*u
    q=rn(a*b,p);rho=rn(b*b,p);theta=rn(b*q,p)
    alpha=rn(rho/theta,p);prod=rn(alpha*q,p)
    assert q==a-4*u
    if p%2==0:
        assert rho==1-6*u and theta==a-8*u and alpha==F(2,3)*(1-u) and prod==1-4*u
    else:
        assert rho==1-4*u and theta==a-6*u and alpha==F(2,3)-u/3 and prod==1-3*u
    assert rn(b-prod,p)==u
    C["seed_parity_checks"]+=1
def rounded_sum_products(pairs,p,mode):
    if mode==3:return rn(sum(a*b for a,b in pairs),p)
    pairs=list(pairs)
    if mode in (2,4):pairs.reverse()
    t=F(0)
    for k,(a,b) in enumerate(pairs):
        fused= mode in (1,2) or (mode==4 and k%2==0)
        t=rn(t+a*b,p) if fused else rn(t+rn(a*b,p),p)
    return t
def mm(rows,x,p,mode):
    return [rounded_sum_products([(a,x[j]) for j,a in row],p,mode) for row in rows]
def dp(x,y,p,mode):return rounded_sum_products(zip(x,y),p,mode)
def ap(x,a,y,p,mode,step):
    return [rn(v+a*w,p) if mode in (1,2,3) or (mode==4 and (j+step)%2==0) else rn(v+rn(a*w,p),p) for j,(v,w) in enumerate(zip(x,y))]
def run_mode(rows,b,d,p,n,mode,h0):
    a=F(3,2);u=p2(-p)
    r=b[:];v=b[:];x=[F(0)]*n
    eps=d*d; w=None
    for i in range(n):
        q=mm(rows,v,p,mode)
        rho=dp(r,r,p,mode);theta=dp(q,v,p,mode)
        assert theta>0 and rho>0
        alpha=rn(rho/theta,p);x=ap(x,alpha,v,p,mode,i)
        rnxt=ap(r,-alpha,q,p,mode,i)
        beta=rn(dp(rnxt,rnxt,p,mode)/rho,p)
        vnew=ap(rnxt,beta,v,p,mode,i)
        r,v=rnxt,vnew
        true=[bi-ti for bi,ti in zip(b,exact_mv(rows,x))]
        assert maxabs(true)>=d/4
        assert ns(true)>2*eps**2*(36*ns(x)+ns(b))
        if i==0:
            w=r[0];assert u/2<=w<=2*u
            if mode==0:assert w==u
            else:
                ideal=(F(2,3)*u-F(8,3)*u*u) if p%2==0 else (F(7,6)*u-F(4,3)*u*u)
                assert w==rn(ideal,p)
            h=h0*w/u; assert F(31,64)<=h<=2
            C["literal_fused_seed"]+=1
        if i+1<=n-2:
            E=w*(a/d)**i;si=(-1)**i*E
            assert abs(r[0]-si)<=10**4*n*d*E
            assert abs(v[0]-d*d-si)<=10**4*n*d*E
            rs=[d if j==i+1 else F(0) for j in range(1,n)]
            ps=[d if j<=i+1 else F(0) for j in range(1,n)]
            assert maxabs([ri-r0 for ri,r0 in zip(r[1:],rs)])<=10**4*d*E
            assert maxabs([vi-v0 for vi,v0 in zip(v[1:],ps)])<=10**4*d*E
            C["tracking_controls"]+=4
        if i+1==n-1:
            assert abs(r[0]-(-1)**(n-2)*h*d)<=10**4*n*d*d
            assert abs(v[0])>=h*d/2
            C["penultimate_high"]+=1
        if i+1==n:
            assert alpha<1000
            assert r[-1]>=d/2
            C["final_low_survives"]+=1
        C["actual_mode_updates"]+=1; C["actual_mode_backward_failures"]+=1
        C["positive_divisors"]+=2
    C["mode_cases"]+=1

def higher(rows,b,d,p,n):
    r=b[:];v=b[:];x=[F(0)]*n
    for i in range(n):
        q=mm(rows,v,p,3);rho=dp(r,r,p,3);theta=dp(q,v,p,3)
        assert theta>0 and rho>0
        al=rn(rho/theta,p);x=ap(x,al,v,p,3,i);r2=ap(r,-al,q,p,3,i)
        be=rn(dp(r2,r2,p,3)/rho,p);v=ap(r2,be,v,p,3,i);r=r2
        tr=[bi-ti for bi,ti in zip(b,exact_mv(rows,x))]
        if ns(tr)<=d**4*ns(x)/16:
            C["higher_precision_success"]+=1;return
    assert False
for n in [4,6,9,16,24,32]:
    for parity in [0,1]:
        B=26+6*n.bit_length();p=(n-1)*B+n+parity
        if p%2!=parity:p+=1
        d,h0=delta_select(n,p);rows,b=matrix(n,p,d)
        v=[d*(n-1)]+[F(n-i) for i in range(1,n)]
        assert sum(a*b for a,b in zip(v,exact_mv(rows,v)))==(n-1)*d
        assert ns(v)>=F((n-1)**3,3)
        C["exact_condition_witness"]+=1
        for mode in range(5):run_mode(rows,b,d,p,n,mode,h0)
        higher(rows,b,d,p+4*abs(flog(d))+128,n)
        C["distinct_input_cases"]+=1
        C["max_dimension"]=max(C["max_dimension"],n)
        C["max_precision"]=max(C["max_precision"],p)
print(json.dumps(dict(C),sort_keys=True))

