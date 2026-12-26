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
def run(rows,b,d,p,n,check_lower=False,h=None,origp=None):
    a=F(3,2);u=p2(-p)
    r=b[:];v=b[:];x=[F(0)]*n
    eps=d*d
    accepted=False
    for i in range(n):
        q=sparse_mv(rows,v,p)
        rho=dot(r,r,p);theta=dot(q,v,p)
        if not check_lower and not theta:
            assert accepted
            break
        assert theta>0 and rho>0
        alpha=rn(rho/theta,p)
        x=axpy(x,alpha,v,p)
        rnxt=axpy(r,-alpha,q,p)
        rho2=dot(rnxt,rnxt,p)
        beta=rn(rho2/rho,p)
        vnew=axpy(rnxt,beta,v,p)
        r,v=rnxt,vnew
        true=[bi-ti for bi,ti in zip(b,exact_mv(rows,x))]
        if check_lower:
            assert maxabs(true)>=d/4
            # ||A||<=6, use an UPPER bound on combined backward denominator.
            assert ns(true)>2*eps**2*(36*ns(x)+ns(b))
            assert maxabs(x)<=10*n
            if i==0:assert r[0]==u
            if i+1<=n-2:
                E=u*(a/d)**i;si=(-1)**i*E
                assert abs(r[0]-si)<=10**4*n*d*E
                assert abs(v[0]-d*d-si)<=10**4*n*d*E
                rs=[d if j==i+1 else F(0) for j in range(1,n)]
                ps=[d if j<=i+1 else F(0) for j in range(1,n)]
                assert maxabs([ri-r0 for ri,r0 in zip(r[1:],rs)])<=10**4*d*E
                assert maxabs([vi-v0 for vi,v0 in zip(v[1:],ps)])<=10**4*d*E
                C["uniform_tracking_controls"]+=4
            if 1<=i<=n-2:
                assert abs(alpha*d-1)<=10**4*d
                C["small_alpha_controls"]+=1
            if i+1==n-1:
                assert abs(r[0]-(-1)**(n-2)*h*d)<=10**4*n*d*d
                assert abs(v[0])>=h*d/2
                assert r[-1]>=d/2
                C["penultimate_high_controls"]+=3
            if i+1==n:
                assert alpha<1000
                assert r[-1]>=d/2
                C["last_low_unsolved"]+=1
            C["literal_RN_updates"]+=1; C["actual_backward_failures"]+=1
            C["positive_divisors"]+=2
            C["true_residual_gap"]+=1
        else:
            # Sufficient exact combined error test, not only recursive residual.
            if ns(true)<=eps**2*ns(x)/16:
                accepted=True; C["higher_precision_success"]+=1
                C["higher_precision_updates"]+=i+1
                break
    if not check_lower:assert accepted,(n,p)

for p in range(20,300):seed_check(p)
cases=[]
for n in [4,5,8,12,20,32,48]:
    for parity in [0,1]:
        B=30+8*(n-1).bit_length()
        p=(n-1)*B+n+parity
        if p%2!=parity:p+=1
        d,h=delta_select(n,p)
        rows,b=matrix(n,p,d)
        run(rows,b,d,p,n,True,h)
        run(rows,b,d,p+4*abs(flog(d))+128,n,False)
        cases.append((n,p,flog(d)))
        C["actual_cases"]+=1
        C["max_precision"]=max(C["max_precision"],p)
        C["max_dimension"]=max(C["max_dimension"],n)
        C["even_precision_cases"]+=int(p%2==0)
        C["odd_precision_cases"]+=int(p%2==1)
print(json.dumps(dict(C),sort_keys=True))

