#!/usr/bin/env python3
"""Exact rational controls for the n-update CG precision proof."""
from fractions import Fraction as F
from math import factorial,isqrt
from collections import Counter
import json
C=Counter()

def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))
def ns(x): return dot(x,x)
def add(x,y): return [a+b for a,b in zip(x,y)]
def sub(x,y): return [a-b for a,b in zip(x,y)]
def sc(a,x): return [a*b for b in x]
def dg(l,x): return [a*b for a,b in zip(l,x)]
def p2(e): return F(2**e) if e>=0 else F(1,2**(-e))
def flog(x):
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<p2(e):e-=1
    assert p2(e)<=x<p2(e+1)
    return e
def ceil_log(x):
    e=flog(x)
    return e if x==p2(e) else e+1
def rn(x,p):
    if not x:return F(0)
    if x<0:return -rn(-x,p)
    h=p2(flog(x)-p+1)
    q=x/h;k,r=divmod(q.numerator,q.denominator)
    if 2*r>q.denominator or (2*r==q.denominator and k%2):k+=1
    y=h*k
    assert abs(y-x)<=p2(-p)*x
    return y
def rv(v,p):return [rn(x,p) for x in v]
def sqrt_approx(x,bits):
    assert x>=0
    a=isqrt((x.numerator << (2*bits))//x.denominator)
    z=F(a,2**bits)
    assert z*z<=x<(z+p2(-bits))**2
    return z
def unit_of(v,bits):
    # Return actual rational unit line near v, with e0>=0.
    if ns(v)==0:return [F(1),F(0)]
    if v[0]<0:v=sc(-1,v)
    # Normalize scale before taking absolute-precision square root.
    scale=max(abs(x) for x in v); v=sc(1/scale,v)
    l=sqrt_approx(ns(v),bits)
    t=v[1]/(l+v[0])
    # Round t onto short grid; rational circle gives EXACT norm one.
    t=rn(t,bits)
    d=1+t*t
    e=[(1-t*t)/d,2*t/d]
    assert ns(e)==1
    assert ns(v)-dot(e,v)**2 < p2(-bits+8)
    return e
def wedge(a,b):return a[0]*b[1]-a[1]*b[0]
def perp2(e,bank):return sum(ns(v)-dot(e,v)**2 for v in bank)
def proj(e,v):return v[:-2]+[dot(e,v[-2:])]
def aug(n,B):
    m=n-1; delta=p2(-B)
    small=[delta*i*i for i in range(1,m+1)]
    prod=delta**m*factorial(m)**2
    gap=p2(ceil_log(prod));lam=small+[F(1),1+gap]
    assert prod<=gap<=2*prod and sum(small)<F(1,16)
    L=[]
    for i,xi in enumerate(lam):
        z=F(1)
        for j,xj in enumerate(lam):
            if i!=j:z*=(-xj)/(xi-xj)
        L.append(z)
        C["lagrange_cells"]+=1
        if i<m:
            f=F(2*factorial(m)**2,factorial(m-i-1)*factorial(m+i+1))
            assert abs(z)==f*(1+gap)/((1-xi)*(1+gap-xi))
            assert f<=2
        else:assert abs(z)<=4
    assert sum(map(abs,L))<=16*n
    # Polynomial coefficients represented by evaluation recurrence; exact CG r_i itself.
    b=[F(1)]*m+[F(3),F(4)]
    rs=[b];ps=[b];xs=[[F(0)]*(m+2)]; al=[];be=[];th=[]
    for i in range(n):
        r,p,x=rs[-1],ps[-1],xs[-1]
        q=dg(lam,p);theta=dot(p,q);a=ns(r)/theta
        nr=sub(r,sc(a,q));beta=ns(nr)/ns(r)
        np=add(nr,sc(beta,p));nx=add(x,sc(a,p))
        rs.append(nr);ps.append(np);xs.append(nx);al.append(a);be.append(beta);th.append(theta)
        # Exact Lagrange sum of residual polynomial at zero.
        assert sum(Lj*rj/bj for Lj,rj,bj in zip(L,nr,b))==1
        assert ns(nr)>=F(1,(16*n)**2)
        assert ns(np)>=ns(nr)
        assert ns(np)<=2*ns(nr)/delta
        assert ns(nr)<= 2*ns(b)/delta
        assert a<=1/delta and beta<=2/delta
        assert abs(wedge(nr[-2:],np[-2:]))<=F(i+1,2)*gap*ns(nr)
        C["augmented_iterations"]+=1; C["wedge_bounds"]+=1
        # Exact complex realification: real coefficient inner product, imaginary defect need not vanish.
        z,w=p[-2:];qh,qj=q[-2:]
        real_high=z*qh+w*qj; imag_high=z*qj-w*qh
        assert real_high==z*z+(1+gap)*w*w and imag_high==gap*z*w
        assert theta==dot(p[:-2],q[:-2])+real_high
        C['complex_real_part_controls']+=1
        # Physical true residual differs only last imaginary term.
        true=list(nr);true[-1]+=gap*nx[-1]
        assert ns(true)>=F(1,(32*n)**2)
        eps=p2(flog(delta**2/F(10**6*n**4)))
        assert ns(true)>2*eps**2*(ns(nx)+ns(b))
        C["complex_matvec_residual"]+=1
    return delta,gap,lam,rs,ps,xs,al,be,th
def controls(n,B):
    delta,gap,lam,rs,ps,xs,al,be,th=aug(n,B)
    # Work with exact rational unit direction near dominant column, not SVD.
    bits=6*n*B+100
    es=[[F(3,5),F(4,5)]]
    for i in range(1,n+1):
        bank=[rs[i][-2:],ps[i][-2:]]
        e=unit_of(max(bank,key=ns),bits)
        # dominant column gives perp² <=2|det|, plus tiny approximation
        assert perp2(e,bank)<=4*n*gap*ns(rs[i])
        if dot([dot(e,v) for v in bank],[dot(es[-1],v) for v in bank])<0:e=sc(-1,e)
        diff=ns([dot(sub(e,es[-1]),v) for v in bank])
        assert diff<=F(10**5)*delta**(-4)*n*gap*ns(rs[i-1])
        es.append(e);C["line_alignments"]+=1
    rbs=[];pbs=[];ss=[]
    for i in range(n+1):
        r0=proj(es[i],rs[i]);p=proj(es[i],ps[i])
        s=sqrt_approx(ns(rs[i])/ns(r0),bits)
        r=sc(s,r0)
        assert abs(ns(r)-ns(rs[i]))<=p2(-bits+20)*max(F(1),ns(rs[i]))
        assert 1-p2(-bits)<=s<=1+8*n*gap
        ss.append(s);rbs.append(r);pbs.append(p)
        C["physical_fold_norms"]+=1
    assert rbs[0]==pbs[0]==[F(1)]*(n-1)+[F(5)]
    b=rbs[0];A=lam[:-2]+[F(1)];x=[[F(0)]*n];qs=[]
    for i in range(n):
        p=pbs[i];r=rbs[i]
        q0=proj(es[i],dg(lam,ps[i]))
        c=(th[i]-dot(p,q0))/ns(p)
        q=add(q0,sc(c,p));qs.append(q)
        assert dot(p,q)==th[i]
        assert ns(sub(q,dg(A,p)))<= (F(10**4)*n/delta*gap)**2*ns(p)
        f=sub(rbs[i+1],sub(r,sc(al[i],q)))
        g=sub(pbs[i+1],add(rbs[i+1],sc(be[i],p)))
        norm_guard=F(10**9)*delta**(-6)*n*gap*ns(rs[i])
        assert ns(f)<=norm_guard and ns(g)<=norm_guard
        x.append(add(x[-1],sc(al[i],p)))
        rtrue=sub(b,dg(A,x[-1]))
        assert ns(rtrue)>=F(1,(64*n)**2)
        eps=p2(flog(delta**2/F(10**6*n**4)))
        assert ns(rtrue)>2*eps**2*(ns(x[-1])+ns(b))
        C["real_fold_matvec"]+=1; C["real_fold_axpy_defects"]+=2
        C["real_true_residual"]+=1
    # Actual p-bit binary stored block states, RN divisions, all tests exact Fraction.
    # Choose moderately conservative width; if a particular fixture needs a
    # larger allowed error, decrease width slightly until exact model checks pass.
    p=max(B+16,(-flog(gap))//2-B-20)
    def block(p):
        u=p2(-p);cap=F(256*n)*u
        rr=[rv(v,p) for v in rbs];pp=[rv(v,p) for v in pbs]
        qq=[rv(v,p) for v in qs];xx=[rv(v,p) for v in x]
        AA=rv(A,p)
        if AA!=A or rr[0]!=b or pp[0]!=b:return False
        for i in range(n):
            rho=rn(ns(rs[i]),p);rho_next=rn(ns(rs[i+1]),p)
            theta=rn(th[i],p)
            a=rn(rho/theta,p);beta=rn(rho_next/rho,p)
            if ns(sub(qq[i],dg(AA,pp[i])))>cap**2*ns(pp[i]):return False
            if abs(rho-ns(rr[i]))>cap*ns(rr[i]):return False
            if abs(rho_next-ns(rr[i+1]))>cap*ns(rr[i+1]):return False
            if (theta-dot(pp[i],qq[i]))**2>cap**2*ns(pp[i])*ns(qq[i]):return False
            for target,old,coef,other in [(rr[i+1],rr[i],-a,qq[i]),(pp[i+1],rr[i+1],beta,pp[i]),(xx[i+1],xx[i],a,pp[i])]:
                if ns(sub(target,add(old,sc(coef,other))))>cap**2*(ns(old)+coef*coef*ns(other)):return False
            tr=sub(b,dg(AA,xx[i+1]))
            if ns(tr)<=2*eps**2*(ns(xx[i+1])+ns(b)):return False
        return True
    while p>B+16 and not block(p):p-=1
    assert block(p),(n,B,p)
    assert p>= B+16
    C["literal_pbit_iterations"]+=n;C["literal_kernel_controls"]+=7*n
    C["min_literal_bits"]=min(C.get("min_literal_bits",p),p)
    C["max_literal_bits"]=max(C.get("max_literal_bits",0),p)
    C["cases"]+=1

for n,B in [(8,70),(10,56),(12,48),(9,80),(11,70)]:
    controls(n,B)

# Actual ordinary deterministic binary RN controls of the sufficient side.
def rn_dot(x,y,p):
    t=F(0)
    for a,b in zip(x,y):t=rn(t+rn(a*b,p),p)
    return t
def rn_mv(A,x,p):return [rn_dot(row,x,p) for row in A]
def rn_ax(a,x,y,p):return [rn(b+rn(a*c,p),p) for b,c in zip(x,y)]
def matvec(A,x):return [dot(row,x) for row in A]
def exact_rn_case(lam,b,p):
    n=len(b)
    # Dyadic normalized Walsh 4-by-4, fixed exact, no structural tool dependency.
    H=[[F(1,2),F(1,2),F(1,2),F(1,2)],[F(1,2),-F(1,2),F(1,2),-F(1,2)],[F(1,2),F(1,2),-F(1,2),-F(1,2)],[F(1,2),-F(1,2),-F(1,2),F(1,2)]]
    assert n==4
    A=[[sum(H[i][k]*lam[k]*H[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    A=[rv(row,p) for row in A];b=rv(b,p)
    r=b[:];d=b[:];x=[F(0)]*n
    eps=p2(-24)
    for i in range(n+1):
        exact=sub(b,matvec(A,x))
        trueval=ns(exact)
        if trueval<=eps**2*ns(x)/16:
            C["actual_RN_accepted"]+=1;C["actual_RN_updates"]+=i
            return
        assert i<n
        q=rn_mv(A,d,p);theta=rn_dot(q,d,p);rho=rn_dot(r,r,p)
        assert theta>0 and rho>0
        alpha=rn(rho/theta,p);x=rn_ax(alpha,x,d,p);r2=rn_ax(-alpha,r,q,p)
        beta=rn(rn_dot(r2,r2,p)/rho,p);d=rn_ax(beta,r2,d,p);r=r2
    assert False
for B in [5,15,32,55]:
    for b in [[F(1),F(2),F(3),F(4)],[F(7,8),F(-2),F(3,4),F(-5)]]:
        exact_rn_case([F(1),F(1,2),p2(-B),3*p2(-B)],b,p=64+64*B)
print(json.dumps(dict(C),sort_keys=True))

