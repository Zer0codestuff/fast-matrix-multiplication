#!/usr/bin/env python3
from fractions import Fraction as F
import random,json
from collections import Counter
class Z:
    __slots__=("r","i")
    def __init__(self,r=0,i=0):
        if isinstance(r,Z):
            self.r,self.i=r.r,r.i
        else:self.r,self.i=F(r),F(i)
    def __add__(a,b):
        b=Z(b);return Z(a.r+b.r,a.i+b.i)
    __radd__=__add__
    def __neg__(a):return Z(-a.r,-a.i)
    def __sub__(a,b):return a+-Z(b)
    def __rsub__(a,b):return Z(b)+-a
    def __mul__(a,b):
        b=Z(b);return Z(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r)
    __rmul__=__mul__
    def cj(a):return Z(a.r,-a.i)
    def sq(a):return a.r*a.r+a.i*a.i
    def __truediv__(a,b):
        b=Z(b);c=a*b.cj();return Z(c.r/b.sq(),c.i/b.sq())
    def __rtruediv__(a,b):return Z(b)/a
    def __pow__(a,n):
        if n<0:return (1/a)**(-n)
        r=Z(1)
        while n:
            if n&1:r=r*a
            a=a*a;n//=2
        return r
    def __eq__(a,b):
        b=Z(b);return a.r==b.r and a.i==b.i
    def __bool__(a):return bool(a.r or a.i)
    def __repr__(a):return f"Z({a.r},{a.i})"
C=Counter();rng=random.Random(257501)
def ck(x,key,n=1):
    assert x,key;C[key]+=n
def dot(a,b):return sum(x.cj()*y for x,y in zip(a,b))
def star(A):return [[a.cj() for a in c] for c in zip(*A)]
def conj(A):return [[a.cj() for a in r] for r in A]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def eye(n):return [[Z(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[Z(v[i]) if i==j else Z() for j in range(len(v))] for i in range(len(v))]
def sub(A,B):return [[a-b for a,b in zip(x,y)] for x,y in zip(A,B)]
def inv(A):
    n=len(A);X=[a+e for a,e in zip(A,eye(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if X[i][j]);X[i],X[j]=X[j],X[i]
        t=X[j][j];X[j]=[x/t for x in X[j]]
        for i in range(n):
            if i!=j:
                t=X[i][j];X[i]=[x-t*y for x,y in zip(X[i],X[j])]
    return [r[n:] for r in X]
def det(A):
    X=[list(a) for a in A];n=len(X);d=Z(1)
    for j in range(n):
        i=next((i for i in range(j,n) if X[i][j]),None)
        if i is None:return Z()
        if i!=j:X[i],X[j]=X[j],X[i];d=-d
        t=X[j][j];d=d*t
        for i in range(j+1,n):
            u=X[i][j]/t
            for k in range(j+1,n):X[i][k]=X[i][k]-u*X[j][k]
            X[i][j]=Z()
    return d
def chart(z,k,d):
    return [[x**i / y for i in range(k)] for x,y in zip(z,d)]
def gram(z,w,k,d):
    A=chart(z,k,d);G=mm(star(A),mm(diag(w),A));B=mm(star(A),mm(diag([x*y for x,y in zip(z,w)]),A))
    return A,G,B
def pencil(z,w,k,d,t):
    _,G,B=gram(z,w,k,d);return det([[t*g-b for g,b in zip(x,y)] for x,y in zip(G,B)])
def circle(t):return Z((1-t*t)/(1+t*t),2*t/(1+t*t))
def eq(A,B,key):
    ck(A==B,key,sum(len(a) for a in A))
def rows(vals,rng):
    return [Z(rng.randint(-6,6),rng.randint(-6,6)) for _ in vals]
import math
def padd(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def pmul(a,b):
    u=[F() for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):u[i+j]+=x*y
    return u
def pscale(a,s):return [x*s for x in a]
def pev(a,t):
    y=F(0)
    for x in reversed(a):y=y*t+x
    return y
def cheb_poly(n,x=(0,1)):
    a=[F(1)]; b=list(map(F,x))
    if n==0:return a
    for _ in range(1,n):a,b=b,padd(pscale(pmul(x,b),2),pscale(a,-1))
    return b
def cheb(n,x):
    a=F(1);b=F(x)
    if n==0:return a
    for _ in range(1,n):a,b=b,2*x*b-a
    return b
def moments_roots(poly,s):
    r=len(poly)-1;mon=[x/poly[-1] for x in poly];M=[F(r)]
    for k in range(1,s+1):
        if k<=r:
            val=sum(mon[r-j]*M[k-j] for j in range(1,k)) + k*mon[r-k]
        else:
            val=sum(mon[r-j]*M[k-j] for j in range(1,r+1))
        M.append(-val)
    return M
def sum_at_roots(poly,M):return sum(u*v for u,v in zip(poly,M))
for r in range(2,20):
    D=r-1
    pol=[cheb_poly(k) for k in range(r+1)]
    M=moments_roots(pol[r],2*D)
    for i in range(r):
        for j in range(r):
            want=0 if i!=j else r if i==0 else F(r,2)
            ck(sum_at_roots(pmul(pol[i],pol[j]),M)==want,"exact_chebyshev_root_grid_orthogonality")
    vstar=1+F(2,9+r*r)
    a=[F(1,r)]
    for i in range(1,r):a=padd(a,pscale(pol[i],2*cheb(i,vstar)/r))
    for k in range(r):
        ck(sum_at_roots(pmul(a,pol[k]),M)==cheb(k,vstar),"exact_chebyshev_evaluation_weights")
    ck(sum_at_roots(pmul(a,a),M)==(1+2*sum(cheb(i,vstar)**2 for i in range(1,r)))/r,"exact_weight_l2_norm_formula")
def lagrange(nodes,x):
    out=[]
    for j,y in enumerate(nodes):
        a=F(1)
        for k,r in enumerate(nodes):
            if k!=j:a*=(x-r)/(y-r)
        out.append(a)
    return out
for r in range(3,12):
    nodes=[circle(F(j+2,2*r+1)) for j in range(r)]
    a=lagrange([z.r for z in nodes],F(1))
    for k in range(-r+1,r):
        ck(sum(t*(z**k+z.cj()**k)/2 for t,z in zip(a,nodes))==1,"literal_paired_laurent_interpolation")
    ys=[F(j+1,r+2) for j in range(r)];w=lagrange([x*x for x in ys],F(0))
    for k in range(1,2*r):
        ck(sum(t*(x**k+(-x)**k)/2 for t,x in zip(w,ys))==0,"literal_symmetric_hidden_zero_interpolation")
for case in range(12):
    n=3+case%3;k=2+case%3
    labels=[Z(F(rng.randint(-6,6),10),F(rng.randint(-6,6),10)) for _ in range(n)]
    v=[Z(i+1,0) for i in range(n)];vv=dot(v,v).r
    U=sub(eye(n),[[2*a*b.cj()/vv for b in v] for a in v])
    eq(mm(star(U),U),eye(n),"exact_normal_rotation")
    A=mm(mm(U,diag(labels)),star(U))
    g0=[[Z(rng.randint(1,3),rng.randint(-2,2))] for _ in range(n)]
    g=mm(U,g0);powers=[[r[0] for r in g]]
    for i in range(2*k):powers.append([r[0] for r in mm(A,[[x] for x in powers[-1]])])
    mom=[[dot(u,v) for v in powers] for u in powers]
    weights=[x[0].sq() for x in g0]
    for i in range(len(powers)):
        for j in range(len(powers)):
            ck(mom[i][j]==sum(w*z.cj()**i*z**j for w,z in zip(weights,labels)),"literal_one_sided_mixed_moments")
    center=Z(F(1,7),F(-2,9));B=F(1,64);T=F(9)
    P=cheb_poly(k,((T+B)/(T-B),-2/(T-B)));P=pmul(P,P)
    direct=sum(w*pev(P,(z-center).sq()) for z,w in zip(labels,weights))
    actual=Z()
    for d,coef in enumerate(P):
        for i in range(d+1):
            for j in range(d+1):
                f=coef*math.comb(d,i)*math.comb(d,j)*(-center.cj())**(d-i)*(-center)**(d-j)
                actual+=f*mom[i][j]
    ck(actual==direct,"literal_polyanalytic_bump_values")
for eps in [F(1,8),F(1,16),F(1,32)]:
    B=(eps/4)**2;T=F(9);d=1;mass_ratio=4096
    x=lambda t:(T+B-2*t)/(T-B)
    while cheb(d,x(B/64))**2<=4*mass_ratio:d*=2
    ck(cheb(d,x(B/64))**2>4*mass_ratio,"literal_near_bump_amplification")
    for t in (F(0),B/128,B/64):
        ck(cheb(d,x(t))**2>=cheb(d,x(B/64))**2,"literal_near_bump_guard")
    for t in (B,B*2,T/2,T):
        ck(B<=t<=T and cheb(d,x(t))**2<=1,"literal_far_bump_guard")
for h in range(1,16):
    for L in (h+5,2*h+11,100+h):
        nu=L-h+1
        e1=F(1,nu-1);e2=F(1,(nu-1)*(nu-2))
        ck((L-h)*e1==1,"complex_score_mean")
        ck((L-h)**2*e2-2*(L-h)*e1+1==F(1,L-h-1),"complex_score_gamma_variance")
        e1=F(1,nu-2);e2=F(1,(nu-2)*(nu-4))
        ck((L-h-1)*e1==1,"real_score_mean")
        ck(((L-h-1)**2*e2-2*(L-h-1)*e1+1)/4==F(1,2*(L-h-3)),"real_score_chi_variance")
for case in range(20):
    n=2+case%4;X=[[Z(rng.randint(-3,3),rng.randint(-3,3)) for j in range(n)] for i in range(n)]
    W=mm(star(X),X);W=padd([],[]) if False else [[w+ (1 if i==j else 0) for j,w in enumerate(row)] for i,row in enumerate(W)]
    u=[[Z(rng.randint(-2,2),rng.randint(-2,2))] for _ in range(n)]
    B=mm(u,star(u));s=F(1,7)
    shifted=[[a+s*b for a,b in zip(x,y)] for x,y in zip(W,B)]
    c=mm(mm(star(u),inv(W)),u)[0][0]
    ck(det(shifted)==det(W)*(1+s*c),"literal_rank_one_density_score_determinant")
for n in range(3,30):
    for i in range(1,6):
        z=circle(F(i,1000));s=sum(z**k for k in range(n))
        D=n*n-s.sq();pair=sum(1-(z**(a-b)).r for a in range(n) for b in range(n))
        ck(D==pair,"literal_cue_pair_intensity_numerator")
        ck(D<=(1-z.r)*sum((a-b)**2 for a in range(n) for b in range(n)),"literal_cue_quadratic_gap_guard")
for n in range(2,12):
    eps=F(1,100000)
    truth=[circle(F(j,n+1)) for j in range(n)]
    reports=[circle(F(j,n+1)+k*eps/8) for j in range(n) for k in (-1,0,1)]
    # connected components using exact squared chord threshold
    remaining=set(range(len(reports)));groups=[]
    while remaining:
        group={remaining.pop()};changed=True
        while changed:
            close={i for i in remaining if any((reports[i]-reports[j]).sq()<=(2*eps)**2 for j in group)}
            changed=bool(close);remaining-=close;group|=close
        groups.append(group)
    ck(len(groups)==n,"literal_support_cluster_count")
    prod1=Z(1);prod2=Z(1)
    for x in truth:prod1*=x
    for group in groups:prod2*=reports[min(group)]
    ck((prod1-prod2).sq()<=(2*n*eps)**2,"literal_determinant_support_product_guard")
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
