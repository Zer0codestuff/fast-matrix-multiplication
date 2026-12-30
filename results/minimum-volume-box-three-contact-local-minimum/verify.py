#!/usr/bin/env python3
"""Finite exact arithmetic checks for the three-contact local-minimum theorem.
No continuous or floating-point optimizer, square-root approximation, or inputs.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json

C=Counter()
I=((Q(1),Q(0),Q(0)),(Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(1)))

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(k,a): return tuple(k*x for x in a)
def neg(a): return mul(-1,a)
def sub(a,b): return add(a,neg(b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c): return dot(a,cross(b,c))
def norm2(a): return dot(a,a)


def derivatives(A,B):
    om=(A,B,Q(1)); dom=(-B*(A*A+1),A*(B*B+1),Q(0))
    d=tuple(cross(om,u) for u in I)
    dd=tuple(add(cross(om,cross(om,u)),cross(dom,u)) for u in I)
    E=(Q(0),B,Q(1)); H=(A,Q(0),Q(1))
    assert dot(E,I[0])==dot(E,d[0])==dot(E,dd[0])==0
    assert dot(H,I[1])==dot(H,d[1])==dot(H,dd[1])==0
    C['edge_constraint_jet_checks']+=6
    for i,j in product(range(3),repeat=2):
        assert dot(I[i],I[j])==(i==j)
        assert dot(d[i],I[j])+dot(I[i],d[j])==0
        assert dot(dd[i],I[j])+2*dot(d[i],d[j])+dot(I[i],dd[j])==0
        C['frame_orthonormality_jet_checks']+=3
    assert dd[0]==add(mul(-(B*B+1),I[0]),mul(A*B,d[0]))
    assert dd[1]==add(mul(-(A*A+1),I[1]),mul(-A*B,d[1]))
    assert dd[2]==(A*(B*B+2),B*(A*A+2),-A*A-B*B)
    return d,dd


def reciprocal(L,a,b,c):
    l,m,n=L
    p=(l,c*l,a*l); q=(c*m,m,b*m); r=(a*n,b*n,n)
    return p,q,r


def curvature():
    gg=[Q(-3),Q(-2),Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1),Q(2),Q(3)]
    hh=[Q(-1),Q(-3,4),Q(-1,2),Q(0),Q(1,2),Q(3,4),Q(1)]
    for A,B in product(gg,repeat=2):
        d,dd=derivatives(A,B)
        for a,b,c in product(hh,repeat=3):
            X=reciprocal((Q(1),)*3,a,b,c)
            sta=(Q(0),)*3
            for u,p in zip(I,X): sta=add(sta,cross(u,p))
            assert sta==(0,0,0)
            l=tuple(dot(p,u) for p,u in zip(X,d))
            assert l==(c-B*a,-c+A*b,B*a-A*b) and sum(l)==0
            actual=sum(dot(p,u) - h*h for p,u,h in zip(X,dd,l))
            closed=-2*(A*A+B*B+1)+2*A*B*c+2*A*a+2*B*b-sum(h*h for h in l)
            assert actual==closed
            bound=-(abs(A)-abs(B))**2-(abs(A)-1)**2-(abs(B)-1)**2
            assert closed<=bound<=0
            C['reciprocal_stationarity_curvature_tests']+=1
            if closed==0:
                assert abs(A)==abs(B)==1 and (a,b,c)==(A,B,A*B) and l==(0,0,0)
                p,q,r=X
                assert q==mul(A*B,p) and r==mul(A,p)
                assert tuple(dot(p,u) for p,u in zip(X,dd))==(-2,-2,4)
                C['exact_curvature_equalities']+=1
    assert C['exact_curvature_equalities']==4


def ext(P,u):
    v=[dot(x,u) for x in P]; lo=min(v); hi=max(v)
    return hi-lo, tuple(i for i,t in enumerate(v) if t==lo), tuple(i for i,t in enumerate(v) if t==hi)


def phys(P,axes):
    nu=[norm2(x) for x in axes]
    assert nu[0]==1 and nu[1]==nu[2]>0
    assert all(dot(axes[i],axes[j])==0 for i,j in ((0,1),(0,2),(1,2)))
    ww=tuple(ext(P,u) for u in axes)
    V=ww[0][0]*ww[1][0]*ww[2][0]/nu[1]
    W2=tuple(a[0]*a[0]/mm for a,mm in zip(ww,nu))
    C['physical_projection_coordinates']+=3*len(P)
    C['physical_frame_checks']+=5
    return V,tuple((a[1],a[2]) for a in ww),W2


def circle(A,B,t):
    D=1+B*B; den=1+D*t*t
    u=((1-D*t*t)/den,2*t/den,-2*B*t/den)
    H=(A,Q(0),Q(1)); v=cross(H,u); w=cross(u,v)
    assert dot((0,B,1),u)==dot(H,v)==0
    assert norm2(v)>0
    return u,v,w


def axis2(t):
    d=1+t*t; u=((1-t*t)/d,Q(0),-2*t/d)
    return u,I[1],cross(u,I[1])


def axis1(t):
    d=1+t*t; v=(Q(0),(1-t*t)/d,2*t/d)
    return I[0],v,cross(I[0],v)


def dedup(L): return tuple(dict.fromkeys(L))


def bank(L,a,b,c,E,H,mask,redundant):
    X=reciprocal(L,a,b,c)
    assert det(*X)!=0
    P=[]; EHS=(E,H,None)
    for i,p in enumerate(X):
        pp=mul(Q(1,2),p)
        if i not in mask: P.extend((pp,neg(pp))); continue
        d=EHS[i]
        step=min(L)/(100*(1+sum(abs(x) for x in d)))
        v1=add(pp,mul(step,d)); v2=sub(pp,mul(step,d))
        P.extend((v1,v2))
        if redundant: P.extend((neg(v1),neg(v2)))
        else: P.append(neg(pp))
    P=dedup(P)
    assert all(all(abs(x)<=L[i]/2 for i,x in enumerate(v)) for v in P)
    base,faces,_=phys(P,I)
    assert base==L[0]*L[1]*L[2]
    for i,(lo,hi) in enumerate(faces):
        want=(2 if redundant else 1,2) if i in mask else (1,1)
        assert (len(lo),len(hi))==want
    C['physical_support_face_count_checks']+=3
    # Centers of the added segments are exactly +/- p/2 as applicable.
    # Their span is all three dimensions, since det(p,q,r) != 0.
    C['physical_full_dimensional_banks']+=1
    return P,faces,base


def physical_generic():
    A0=[Q(-2),Q(-1),Q(0),Q(1),Q(2)]
    F0=[Q(-1,5),Q(0),Q(1,5)]
    t0=Q(1,100000)
    for L0,A,B in product(((1,1,1),(2,3,4),(1,3,2)),A0,A0):
        L=tuple(map(Q,L0)); l,m,n=L
        E=(Q(0),B,Q(1)); H=(A,Q(0),Q(1))
        d,dd=derivatives(A,B)
        for a0,b0,c0 in product(F0,repeat=3):
            a=a0*min(l/n,n/l); b=b0*min(m/n,n/m); c=c0*min(l/m,m/l)
            X=reciprocal(L,a,b,c)
            assert all(abs(p[j])<=L[j] for p in X for j in range(3))
            sta=(Q(0),)*3
            for u,p,z in zip(I,X,L): sta=add(sta,cross(u,mul(1/z,p)))
            assert sta==(0,0,0)
            C['physical_reciprocal_support_checks']+=1
            for red in (False,True):
                P,faces,base=bank(L,a,b,c,E,H,{0,1},red)
                for t in (t0,-t0):
                    axes=circle(A,B,t); vol,F,W=phys(P,axes)
                    assert F==faces and vol<base
                    C['physical_two_or_redundant_contact_curves']+=1
                    C['physical_preserved_exposed_faces']+=6


def physical_equalities():
    L=(Q(1),)*3
    for A,B in product((Q(-1),Q(1)),repeat=2):
        a,b,c=A,B,A*B; p,q,r=reciprocal(L,a,b,c)
        pp=mul(Q(1,2),p); qq=mul(Q(1,2),q)
        # Two opposite corners and two interior-to-face edge endpoints.
        ex=(Q(0),c,a); ey=(c,Q(0),b)
        P=dedup([pp,neg(pp),sub(pp,mul(Q(1,4),ex)),sub(qq,mul(Q(1,4),ey))])
        assert len(P)==4 and det(sub(P[1],P[0]),sub(P[2],P[0]),sub(P[3],P[0]))!=0
        assert all(all(abs(x)<=Q(1,2) for x in v) for v in P)
        base,faces,W0=phys(P,I)
        assert base==1 and W0==(1,1,1)
        assert tuple((len(lo),len(hi)) for lo,hi in faces)==((1,2),(1,2),(1,1))
        C['literal_equality_polytopes']+=1
        for k in (3,10,100,1000,10000):
            for s in (-1,1):
                t=Q(s,100*k)
                V,ff,W=phys(P,circle(A,B,t))
                assert ff==faces and sum(W)==3 and len(set(W))>1 and V<1
                C['actual_fourth_order_descent_checks']+=1
                C['physical_preserved_exposed_faces']+=6


def physical_singular():
    L=(Q(1),Q(2),Q(3)); l,m,n=L
    gg=(Q(-1,7),Q(0),Q(1,7))
    for a0,b0,c0 in product(gg,repeat=3):
        a=a0*min(l/n,n/l); b=b0*min(m/n,n/m); c=c0*min(l/m,m/l)
        for mask,E,H,curve in (
                ({0,1},(0,1,0),(1,0,1),axis2),
                ({0,1},(0,1,0),(1,0,0),axis2),
                ({0,1},(0,1,1),(1,0,0),axis1),
                ({0},(0,1,1),(1,0,0),axis1),
                (set(),(0,1,1),(1,0,0),axis1)):
            E=tuple(map(Q,E)); H=tuple(map(Q,H))
            for red in (False,True):
                P,faces,base=bank(L,a,b,c,E,H,mask,red)
                for t in (Q(1,10000),Q(-1,10000)):
                    V,F,W=phys(P,curve(t))
                    assert F==faces and V<base
                    C['physical_singular_fixed_axis_curves']+=1
                    C['physical_preserved_exposed_faces']+=6


def pa(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def pm(a,b):
    z=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): z[i+j]+=x*y
    return tuple(z)
def ps(k,a): return tuple(k*x for x in a)
def pe(a,t):
    r=0
    for x in reversed(a): r=r*t+x
    return r

def direction_poly(J,point_num):
    v=(Q(0),)
    for x,p in zip(J,point_num): v=pa(v,ps(x,p))
    return v


def triple_polynomials():
    aa=(Q(-2),Q(-1),Q(0),Q(1),Q(2))
    tt=(Q(-1,5),Q(0),Q(1,7),Q(2,9))
    for A,B in product(aa,repeat=2):
        D=1+B*B; den=(Q(1),Q(0),D)
        N=((Q(1),Q(0),-D),(Q(0),Q(2)),(Q(0),-2*B))
        H=(A,Q(0),Q(1)); h_n=direction_poly(H,N)
        for J0 in product((-1,0,1),repeat=3):
            if J0==(0,0,0): continue
            J=tuple(map(Q,J0));
            # J dot (H cross u) = (J cross H) dot u.
            f1=direction_poly(J,N); f2=direction_poly(cross(J,H),N)
            f3=pa(ps(dot(J,H),pm(den,den)),ps(-1,pm(f1,h_n)))
            assert len(f1)<=3 and len(f2)<=3 and len(f3)<=5
            for t in tt:
                u,v,w=circle(A,B,t)
                dd=pe(den,t)
                assert dot(J,u)*dd==pe(f1,t)
                assert dot(J,v)*dd==pe(f2,t)
                assert dot(J,w)*dd*dd==pe(f3,t)
                C['literal_triple_polynomial_identities']+=3
            for F in (f1,f2,f3):
                if not any(F): C['identically_zero_triple_equations']+=1
                elif F[0]==0:
                    j=next(j for j,x in enumerate(F) if x)
                    assert 1<=j<=4
                    C['isolated_rational_parameter_contacts']+=1

if __name__=='__main__':
    curvature(); physical_generic(); physical_equalities(); physical_singular(); triple_polynomials()
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
