#!/usr/bin/env python3
# Exact rational finite controls for the new square-root-lift proof and dither
# (finite fixtures support the analytical all-moment/density result).
from fractions import Fraction as F
from itertools import product
from math import comb,factorial,cos,sin,pi
from functools import lru_cache
import json,random
Z=(F(0),F(0));ONE=(F(1),F(0)); I=(F(0),F(1))
def z(a,b=0):return F(a),F(b)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sc(a,v):return a[0]*v,a[1]*v
def sub(a,b):return add(a,sc(b,-1))
def conj(a):return a[0],-a[1]
def norm(a):return sum(x*x for x in a)
def powz(a,k):
    o=ONE
    for _ in range(k):o=mul(o,a)
    return o
def sumz(a):
    o=Z
    for x in a:o=add(o,x)
    return o
C=dict(dither_outputs=0,dither_moment_checks=0,root_lift_checks=0,root_lift_product_checks=0,conditional_factor_checks=0,coefficient_pairs=0,quartic_norm_checks=0,group_checks=0,guard_profiles=0,deterministic_shell_nodes=0,deterministic_prefix_moments=0)
def cdf3(x):
    if x<=0:return F(0)
    if x>=3:return F(1)
    return sum((-1)**j*comb(3,j)*(x-j)**3 for j in range(int(x)+1))/6
def dither(x,step):
    u=x/step;a=int(u//1);rows=[]
    for j in range(a-5,a+6):
        w=cdf3(F(j)+2-u)-cdf3(F(j)+1-u)
        if w:assert w>0;rows.append((j*step-x,w))
    assert sum(w for _,w in rows)==1
    assert all(abs(q)<=2*step for q,w in rows)
    assert sum(w*q for q,w in rows)==0
    assert sum(w*q*q for q,w in rows)==step**2/3
    assert sum(w*q**3 for q,w in rows)==0
    C['dither_outputs']+=len(rows);C['dither_moment_checks']+=4
    return rows
for x in [F(i,j) for j in range(2,20) for i in range(-2*j,2*j+1)]:
    for step in [F(1,8),F(1,64)]:dither(x,step)
angles=[z(1),z(-1),I,z(0,-1),z(F(3,5),F(4,5)),z(F(5,13),F(-12,13)),z(F(-7,25),F(24,25))]
yvals=[z(F(a,16),F(b,16)) for a,b in product(range(-4,5),repeat=2) if a*a+b*b<=16]
def odd_poly(y,V,l):return sc(add(mul(y,powz(V,l)),mul(conj(y),powz(V,l+1))),1/(1+norm(y)))
for y,root in product(yvals,angles):
    V=mul(root,root);m=2*mul(y,conj(root))[0]/(1+norm(y));assert -1<=m<=1
    for d in range(12):
        got=sc(add(sc(powz(root,d),1+m),sc(powz(sc(root,-1),d),1-m)),F(1,2))
        assert got==(powz(V,d//2) if d%2==0 else odd_poly(y,V,d//2))
        target=powz(mul(y,y),d//2) if d%2==0 else odd_poly(y,mul(y,y),d//2)
        assert target==powz(y,d);C['root_lift_checks']+=2
# Products of conditional odd linear polynomials: evaluate on a deterministic analytic moment point.
for a,b in product(range(7),repeat=2):
    for y0,y1 in product(yvals[::7],repeat=2):
        f0=powz(mul(y0,y0),a//2) if a%2==0 else odd_poly(y0,mul(y0,y0),a//2)
        f1=powz(mul(y1,y1),b//2) if b%2==0 else odd_poly(y1,mul(y1,y1),b//2)
        assert mul(f0,f1)==mul(powz(y0,a),powz(y1,b));C['root_lift_product_checks']+=1
def factor(y,root):
    q=1+2*mul(y,conj(root))[0]/(1+norm(y));assert q>=0;return q
for W,root in product([z(1),z(F(3,5),F(4,5)),z(F(-5,13),F(12,13))],angles):
    for x in [F(2,7),F(-8,13),F(7,11)]:
        step=F(1,64);v=2*step;P=dither(x,step)
        assert sum(w*factor(sc(W,d),root) for d,w in P)<=1+2*v**5
        # Sequential second shadow center depends literally on first rounded value.
        exact=sum(w*factor(sc(W,d),root)*sum(p*factor(sc(W,e),root) for e,p in dither((x+d)**2,step)) for d,w in P)
        assert exact<=(1+2*v**5)**2;C['conditional_factor_checks']+=2
def parts(d,m):
    if m==1:yield(d,);return
    for a in range(d+1):
        for b in parts(d-a,m-1):yield(a,)+b
rng=random.Random(813)
for m in range(2,6):
    for d in range(1,6):
        al=list(parts(d,m));coeff=[rng.randrange(-5,6) for _ in al];sums={};num={}
        for i,a in enumerate(al):
            for j,b in enumerate(al):
                g=tuple(x+y for x,y in zip(a,b));sums[g]=sums.get(g,0)+coeff[i]*coeff[j];num[g]=num.get(g,0)+1
        assert max(num.values())<=comb(2*d,d)
        assert sum(q*q for q in sums.values())<=comb(2*d,d)*sum(c*c for c in coeff)**2
        C['coefficient_pairs']+=len(al)**2;C['quartic_norm_checks']+=1
DEL=F(1,128);rho=F(1,8)
def pow2ceil(v):
    r=1
    while r<v:r*=2
    return r
def guard(m,eta,det):
    R=1
    while (R*eta<2**20 if det else R*R*eta<2**40):R*=2
    ell=1
    while 2**ell<1/eta:ell+=1
    r=F(1);power=2 if det else 4;cap=DEL/2 if det else F(1,16)
    while R*r/rho>cap or m*(R*r/rho)**power>DEL**2*ell/64:r/=2
    v=R*r/rho;assert v<=cap and m*v**power<=DEL**2*ell/64
    assert 2*v>cap or m*(2*v)**power>DEL**2*ell/64
    assert 2*(rho+R*r)/(1+rho+R*r)<F(1,3)
    C['guard_profiles']+=1
    return v,ell
for m in range(1,101):
    for j in range(1,41):
        for eta in [F(1,2**j),F(3,2**(j+2))]:
            for det in [False,True]:guard(m,eta,det)
for _ in range(500):
    vals=[F(rng.randrange(0,51),12800) for j in range(rng.randrange(1,200))];groups=[];s=F(0)
    for x in vals:
        s+=x*x
        if s>=DEL*DEL/4:groups.append(s);s=F(0)
    if s:groups.append(s)
    if not groups:groups=[F(0)]
    assert max(groups)<=DEL*DEL/2 and len(groups)<=1+4*sum(x*x for x in vals)/(DEL*DEL)
    C['group_checks']+=1
assert F(37,16)/3<1
# Deterministic all-moment W prefix with atom already included in k=1.
def inv(A):
    n=len(A);B=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        q=next(j for j in range(i,n) if B[j][i]);B[i],B[q]=B[q],B[i];c=B[i][i];B[i]=[x/c for x in B[i]]
        for j in range(n):
            if i!=j:
                c=B[j][i];B[j]=[x-c*y for x,y in zip(B[j],B[i])]
    return [row[n:] for row in B]
@lru_cache(None)
def tbl(j):
    d=(2,4,8)[j];L=2*d+1;R=pow2ceil(512*L*d)
    U=[z(round(R*cos(2*pi*h/L)),round(R*sin(2*pi*h/L))) for h in range(L)]
    A=[[1]*L]
    for k in range(1,d+1):
        P=[powz(u,k) for u in U];A.extend([[x[0] for x in P],[x[1] for x in P]])
    return R,U,inv(A)
for eta in [F(1,2),F(1,16),F(3,8)]:
    R=pow2ceil(2**20/eta);rows=[(z(F(1,R)),1-eta)]
    for j,rr in enumerate([F(1,4096),F(1,256),F(1,16)]):
        d=(2,4,8)[j];p=F(1,2**(2**j-1))-F(1,2**(2**(j+1)-1));A,U,AI=tbl(j)
        rhs=[F(1)]
        for k in range(1,d+1):
            M=sumz(sc(powz(u,k),w) for u,w in rows);rhs.extend(sc(M,-A**k/(eta*p*rr**k)))
        w=[sum(a*b for a,b in zip(row,rhs)) for row in AI];assert sum(w)==1 and min(w)>F(13,16*len(U))
        rows.extend((sc(u,rr/A),p*eta*q) for u,q in zip(U,w));C['deterministic_shell_nodes']+=len(U)
        for k in range(1,d+1):assert sumz(sc(powz(u,k),w) for u,w in rows)==Z;C['deterministic_prefix_moments']+=1
print(json.dumps(C,sort_keys=True,indent=2))
