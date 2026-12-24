#!/usr/bin/env python3
# Exact rational finite-prefix verification. Shell/Fourier primitives follow
# the accompanying scalar universal holomorphic-grid construction.
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import sin, cos, pi, comb
import json
Z=(F(0),F(0)); ONE=(F(1),F(0))
def z(a,b=0): return (F(a),F(b))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def scale(a,c): return (a[0]*c,a[1]*c)
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def norm(a): return a[0]*a[0]+a[1]*a[1]
def powers(a,d):
    out=[ONE]
    for _ in range(d): out.append(mul(out[-1],a))
    return out
def sumz(vals):
    out=Z
    for a in vals: out=add(out,a)
    return out
def esum(rows,k): return sumz(scale(powers(z0,k)[k],w) for z0,w in rows)
def inv(A):
    n=len(A);B=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        q=next(j for j in range(i,n) if B[j][i]);B[i],B[q]=B[q],B[i]
        den=B[i][i];B[i]=[x/den for x in B[i]]
        for j in range(n):
            c=B[j][i]
            if j!=i and c: B[j]=[x-c*y for x,y in zip(B[j],B[i])]
    return [row[n:] for row in B]
def pow2ceil(v):
    x=1
    while x<v:x*=2
    return x
def rad(j): return (F(1,4096),F(1,256),F(1,16))[j] if j<3 else 1-F(1,2**(j-2))
def deg(j): return (2,4,8)[j] if j<3 else 2**j*(2**(j+1)-1+j+6)
def tail(j): return F(1,2**(2**j-1))
def mass(j): return tail(j)-tail(j+1)
def angular(j): return pow2ceil(max(512*(2*deg(j)+1)*deg(j),8/(rad(j+1)-rad(j))))
def cap(j): return rad(j)*(1+F(2,angular(j)))
@lru_cache(None)
def table(j):
    d=deg(j);n=2*d+1;R=angular(j)
    # Floating trigonometry chooses only candidate Gaussian integers for these
    # small fixtures. All returned coordinates, solves, moments and tests are rational.
    U=[z(round(R*cos(2*pi*h/n)),round(R*sin(2*pi*h/n))) for h in range(n)]
    P=[powers(u,d) for u in U];A=[[1]*n]
    for k in range(1,d+1): A.extend([[p[k][0] for p in P],[p[k][1] for p in P]])
    return U,inv(A)
def nearest(x):return int((x+F(1,2))//1)
def solve(j,b,f=Z):
    d=deg(j);R=angular(j);n=2*d+1;U,AI=table(j)
    fp=powers(f,d);rhs=[F(1)]
    for k in range(1,d+1):
        v=sumz(scale(mul(fp[k-l],b[l]),comb(k,l)*R**l) for l in range(k+1));rhs.extend(v)
    w=[sum(x*y for x,y in zip(row,rhs)) for row in AI]
    assert sum(w)==1 and min(w)>F(13,16*n)
    return U,w
counts=dict(shell_ledgers=0,shared_nodes=0,shared_moments=0,secondary_nodes=0,secondary_moments=0,guard_profiles=0,gram_entries=0,zero_mixed=0,psd_pivots=0,dyadic_values=0)
def shared(eta,R,J):
    # normalized W/R; actual masses retain default atom until final normalization.
    rows=[(z(F(1,R)),1-eta)]; tagged=[(z(1),1-eta,False)]
    for j in range(J+1):
        d=deg(j);rr=rad(j);A=angular(j)
        b=[ONE,Z]+[scale(esum(rows,k),-1/(eta*mass(j)*rr**k)) for k in range(2,d+1)]
        U,w=solve(j,b)
        v=[scale(u,rr/A) for u in U]
        assert max(map(norm,v))<=cap(j)**2<1
        for q,p in zip(v,w):rows.append((q,p*eta*mass(j)));tagged.append((scale(q,R),p*eta*mass(j),True))
        counts['shared_nodes']+=len(v)
        assert sum(p for _,p in rows)==1-eta*tail(j+1)
        assert esum(rows,1)==z(F(1-eta,R))
        for k in range(2,d+1): assert esum(rows,k)==Z;counts['shared_moments']+=1
    total=sum(p for _,p,_ in tagged)
    return [(v,p/total,b) for v,p,b in tagged]
def scalar(x,t,J):
    rows=[];vals=[]
    for j in range(J+1):
        d=deg(j);rr=rad(j);A=angular(j);step=t*rr/A
        c=z(nearest(x[0]/step),nearest(x[1]/step));f=sub(scale(x,1/step),c)
        b=[ONE]+[scale(esum(rows,k),-1/(mass(j)*rr**k)) for k in range(1,d+1)]
        U,w=solve(j,b,f)
        for u,p in zip(U,w):
            q=scale(add(c,u),step);e=scale(sub(q,x),1/t)
            assert norm(e)<=cap(j)**2<1
            assert all(a.denominator&(a.denominator-1)==0 for a in q)
            counts['dyadic_values']+=1
            rows.append((e,p*mass(j)));vals.append((q,p*mass(j)))
        counts['secondary_nodes']+=len(U)
        for k in range(1,d+1):assert esum(rows,k)==Z;counts['secondary_moments']+=1
    total=sum(p for _,p in rows)
    return [(v,p/total) for v,p in vals]
def guard(m,eta):
    R=1
    while R*R*eta<2**40:R*=2
    ell=1
    while 2**ell<1/eta:ell+=1
    a=F(1,16);r=F(1)
    while 2*R*r>a or m*(2*R*r)**4>a**4*ell:r/=2
    s=2*R*r
    assert s<=a and m*s**4<=a**4*ell
    assert 2*s>a or m*(2*s)**4>a**4*ell
    assert R*R*eta>=2**40 and R*R*eta<2**42
    assert r*r<=eta*a*a/4 and m*r**4<=a**4/16
    assert eta**2*ell<=1
    counts['guard_profiles']+=1
    return R,r,ell
for j in range(80):
    assert cap(j)<=rad(j)+(rad(j+1)-rad(j))/4<rad(j+1)<1
    assert angular(j)>=512*(2*deg(j)+1)*deg(j)
    if j<3:
        rho=F(1,15) if j<2 else F(1,7)
        assert cap(j)/rad(j+1)<=rho and 2*rho**(deg(j)+1)/(mass(j+1)*(1-rho))<=F(1,16)
    else:
        assert cap(j)/rad(j+1)<=1-F(1,2**j)
        assert deg(j)//2**j==2**(j+1)-1+j+6
    counts['shell_ledgers']+=1
for m in list(range(1,34))+[2**a for a in range(1,100,3)]:
    for h in range(1,45):
        for eta in [F(1,2**h), F(3,2**(h+2))]: guard(m,eta)
a=F(1,16);assert 2*(a*a/2+9*a**4/16)+4*a*a+72*a**4<F(1,2)
for eta in [F(1,2),F(1,16),F(3,8)]:
    R,r,L=guard(2,eta);shared(eta,R,2)
def sr(x,step):
    a=(x//step)*step;b=a+step
    return [(a,(b-x)/step),(b,(x-a)/step)]
def cart_sr(x,step):
    return [(z(a,b),p*q) for (a,p),(b,q) in product(sr(x[0],step),sr(x[1],step)) if p*q]
def moments(x,step,W,rare,tau,d,secondary):
    # normalized t=1
    M=[[Z for _ in range(d+1)] for _ in range(d+1)]
    for q,p in cart_sr(x,step):
        y=add(x,mul(sub(q,x),W))
        law=scalar(y,tau,1) if rare and secondary else [(y,F(1))]
        for v,w in law:
            if rare and secondary: assert norm(sub(v,x))<=(2*tau)**2
            else: assert norm(sub(v,x))<=tau**2
            P=powers(sub(v,x),d)
            for i,j in product(range(d+1),repeat=2):M[i][j]=add(M[i][j],scale(mul(P[i],conj(P[j])),p*w))
    return M
def psd_exact(A):
    # positive definite fixtures, exact symmetric LDL elimination
    A=[row[:] for row in A]
    for k in range(len(A)):
        assert A[k][k]>0;counts['psd_pivots']+=1
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):A[i][j]-=A[i][k]*A[j][k]/A[k][k]
def block(xs,eta,secondary):
    m=len(xs);R,r,L=guard(m,eta);tau=R*r;step=r/2
    # degree <=2 per variable; choose total-degree <=2 so pseudo-covariance needs <=4.
    inds=[a for a in product(range(3),repeat=m) if 0<sum(a)<=2];n=len(inds)
    M=[[Z for _ in range(n)] for _ in range(n)];means=[Z]*n;P=[[Z for _ in range(n)] for _ in range(n)]
    for W,p,rare in shared(eta,R,1):
        G=[moments(x,step,W,rare,tau,4,secondary) for x in xs]
        for i,a in enumerate(inds):
            e=ONE
            for u,k in zip(G,a):e=mul(e,u[k][0])
            means[i]=add(means[i],scale(e,p))
            for j,b in enumerate(inds):
                e=ONE;h=ONE
                for u,k,l in zip(G,a,b):e=mul(e,u[k][l]);h=mul(h,u[k+l][0])
                M[i][j]=add(M[i][j],scale(e,p));P[i][j]=add(P[i][j],scale(h,p));counts['gram_entries']+=1
    assert all(v==Z for v in means)
    assert all(v==Z for row in P for v in row)
    counts['zero_mixed']+=n+n*n
    H=[[sub(z(i==j),M[i][j]) for j in range(n)] for i in range(n)]
    assert all(H[i][j]==conj(H[j][i]) for i,j in product(range(n),repeat=2))
    A=[[H[i][j][0] for j in range(n)]+[-H[i][j][1] for j in range(n)] for i in range(n)]
    A+=[[H[i][j][1] for j in range(n)]+[H[i][j][0] for j in range(n)] for i in range(n)]
    psd_exact(A)
block([z(F(1,3)),z(F(-2,5))],F(1,2),True)
block([z(F(3,7),F(-2,11)),z(F(-5,13),F(1,9))],F(1,16),True)
block([z(F(1,3)),z(F(2,5)),z(F(4,7))],F(3,8),False)
# Degree-dependent sharp guard. No irrational root needed: compare kth powers.
counts.update(degree_profiles=0,graded_active=0,graded_inactive=0,all_degree_case=0,multinomial_controls=0)
def degree_guard(m,eta,d):
    R,_,ell=guard(m,eta);k=min(d//2,ell);a=F(1,32);r=F(1)
    while 2*R*r>a or (m*(2*R*r)**4)**k*eta>(a**4*k)**k:r/=2
    s=2*R*r;B=m*s**4
    assert s<=a and B**k*eta<=(a**4*k)**k
    assert 2*s>a or (16*B)**k*eta>(a**4*k)**k
    assert m*r**4<=a**4/16 and r*r<=a*a*eta/4
    if d//2>=ell:
        assert B<=2*a**4*ell;counts['all_degree_case']+=1
    else:
        t2=max(F(1),B/(a*a*k))
        assert B/t2<=a*a*k
        if t2>1: assert eta*t2**k<=a**(2*k);counts['graded_active']+=1
        else: counts['graded_inactive']+=1
    counts['degree_profiles']+=1
    return R,r,ell
for m in [1,2,7,32,128,1024,2**20,2**40,2**75,2**100]:
    for h in range(1,37):
        for eta in [F(1,2**h),F(3,2**(h+2))]:
            for d in [2,3,4,5,8,11,16,2*h+3,4*h+5]:degree_guard(m,eta,d)
a=F(1,32);assert 2*(a*a/2+9*a**4/16)+76*a*a<1
from math import factorial
def parts(total,m):
    if m==1:yield(total,);return
    for a in range(total+1):
        for b in parts(total-a,m-1):yield(a,)+b
for m in range(1,7):
    for j in range(1,10):
        q=0
        for alpha in parts(j,m):
            den=1
            for a in alpha:den*=factorial(a)
            q+=(factorial(j)//den)**2;counts['multinomial_controls']+=1
        assert q<=factorial(j)*m**j
assert counts['graded_active']>0 and counts['graded_inactive']>0
# Literal sequential shadow: q1^sh=SR(x), q2^sh=SR((q1^sh)^2).
# Actual rare: provisional at each event uses the shadow error, with independent
# finite-prefix secondary grid laws conditional on current actual x.
counts.update(shadow_trajectories=0,shadow_actual_pairs=0,shadow_diag_ledgers=0)
def shadow_fixture(x,eta):
    R,r,L=guard(2,eta);r/=4;tau=R*r;step=r/2;t=F(1,16)
    # scale default grid t; actual normalized primary errors bounded by r/2.
    truth=scale(mul(x,x),2);mean=Z;pseudo=Z;cc=F(0);total=F(0)
    for (q1,w1) in cart_sr(x,t*step):
        d1=scale(sub(q1,x),1/t);xs=mul(q1,q1)
        for q2,w2 in cart_sr(xs,t*step):
            d2=scale(sub(q2,xs),1/t);counts['shadow_trajectories']+=1
            for W,w,rare in shared(eta,R,1):
                y1=add(x,scale(mul(W,d1),t))
                law1=scalar(y1,t*tau,1) if rare else [(q1,F(1))]
                for a,p1 in law1:
                    y2=add(mul(a,a),scale(mul(W,d2),t))
                    law2=scalar(y2,t*tau,1) if rare else [(q2,F(1))]
                    for b,p2 in law2:
                        err=sub(add(b,mul(a,a)),truth);p=w1*w2*w*p1*p2
                        total+=p;mean=add(mean,scale(err,p));pseudo=add(pseudo,scale(mul(err,err),p));cc+=p*norm(err)
                        counts['shadow_actual_pairs']+=1
    ideal=16*norm(x)*t*t+4*t**4+t*t
    assert total==1 and mean==pseudo==Z and cc<=ideal
shadow_fixture(z(F(1,3)),F(1,4))
# Conditional diagonal Gram Young factors, exact arithmetic ledger.
a=F(1,64);eps=F(1,16)
for v in [F(1,2**b) for b in range(3,30)]:
    assert eps+2*v*v<=F(1,8)
    for t2 in [F(1),F(2),F(13,5),F(100)]:
        # scaled constant coupling squared upper follows geometric series.
        assert (v**4/t2)*(1+v*v)/(1-v**4/t2)<=4*v**4/t2
        assert v*v+(v**4/t2)*(1+v*v)/(1-v**4/t2)<=2*v*v
        # scalar 2x2 worst-bound PSD after Young diagonal enlargement.
        D0=64*v**4/t2;D1=eps
        assert D0*D1>=4*v**4/t2
        counts['shadow_diag_ledgers']+=1
assert 64*a**2<=F(1,16) and 128*a**4<=F(1,16)
print(json.dumps(counts,sort_keys=True,indent=2))
