#!/usr/bin/env python3
"""Replay dyadic polynomial-to-packet transport with exact acceptance checks."""
from collections import Counter, defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import atan2, cos, pi, sin, comb, ceil as ceil_float
import json

from catalyst_exponential import pi_interval, poly_mul

PI="3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513282306647"

def catalyst_family(a,r):
    g=Counter({i:(-1)**i*comb(2*r,i) for i in range(2*r+1)})
    g.update({0:(a+1)**2,1:-2*a*(a+1),2:a*a})
    return dict(g)

def packet_polys(G):
    d=max(G)
    assert G[0]>0 and G[d]>0
    A={i:2*sum(abs(G.get(k,0)) for k in (i-1,i,i+1)) for i in range(d+1)}
    A={i:v for i,v in A.items() if v}
    B=Counter({i:5*v for i,v in A.items()})
    B.update(poly_mul(G,{-1:2,0:-5,1:2}))
    assert all(v>=0 for v in B.values())
    B=dict(+B)
    assert all(A.get(i,0)>=g for i,g in G.items())
    dims=lambda P,s:[s*sum(n*b for i,n in P.items() for b,c in [width(i,d,0)]),
                     s*sum(n*c for i,n in P.items() for b,c in [width(i,d,0)]),
                     s*s*2**(d+2)*sum(P.values())]
    u,v=dims(A,5),dims(B,1)
    assert u[:2]==v[:2] and sum(B.values())==5*sum(A.values())-sum(G.values())
    # Verify the full base hinge polynomial using separately evaluated rational hinges.
    delta={i:F(2)**(d+1-i)*(B.get(i,0)-5*A.get(i,0)) for i in A.keys()|B.keys()}
    h=lambda t:sum(w*max(0,F(4)**i-t) for i,w in delta.items())
    for i in range(-4,d+6):
        assert h(F(4)**i)==3*2**(d+1+i)*G.get(i,0)
    return A,B,u,v

def width(i,d,L):
    return 2**(i+1), 2**(d+1+L-i)

def grouped(G,K):
    A,B,u,v=packet_polys(G)
    d,L=max(G),max(K)
    Ak,Bk,X=poly_mul(A,K),poly_mul(B,K),poly_mul(G,K)
    assert all(0<=v<=Ak.get(i,0) for i,v in X.items())
    T=Counter()
    for i,n in Ak.items():
        x=X.get(i,0)
        T[i]+=5*(n-x); T[i-1]+=2*x; T[i+1]+=2*x
        b,c=width(i,d,L); bl,cl=width(i-1,d,L); br,cr=width(i+1,d,L)
        assert 2*(bl+br)==5*b and 2*(cl+cr)==5*c
    assert dict(+T)==Bk
    dst=[sum(n*2**j for j,n in K.items()),2**L*sum(K.values()),
         sum(n*2**(L-j) for j,n in K.items())]
    return dict(source_calls=sum(A.values()),target_calls=sum(B.values()),
                source_dims=u,target_dims=v,catalyst_log2_floor=[t.bit_length()-1 for t in dst],
                catalyst_degree=L, positive_GK_terms=len(X), K_max_bits=max(K.values()).bit_length())

def literal(G,K):
    A,B,_,_=packet_polys(G)
    d,L=max(G),max(K)
    S=[i for i,n in A.items() for _ in range(n)]
    T=[i for i,n in B.items() for _ in range(n)]
    C=[j for j,n in K.items() for _ in range(n)]
    X=Counter(poly_mul(G,K)); slots=defaultdict(list)
    for (t,i),(h,j) in product(enumerate(T),enumerate(C)):
        slots[i+j].append((t,h))
    have,want=Counter(),Counter()
    for i,j in product(S,C):
        q=i+j
        if X[q]:
            X[q]-=1; ks=(q-1,q-1,q+1,q+1)
        else:
            ks=(q,)*5
        R,V=[],[]
        for k in ks:
            t,h=slots[k].pop()
            b,c=width(T[t],d,0)
            R.extend((t,h,u,x) for u,x in product(range(b),range(2**C[h])))
            V.extend((t,h,w,y) for w,y in product(range(c),range(2**(L-C[h]))))
        assert tuple(map(len,(R,V)))==tuple(5*s for s in width(q,d,L))
        for (t,h,u,x),(tt,hh,w,y) in product(R,V):
            if (t,h)==(tt,hh):
                have[((t,u,h,x),(t,u,w,h,x,y),(t,w,h,y))]+=1
    assert not any(X.values()) and not any(slots.values())
    for (t,i),(h,j) in product(enumerate(T),enumerate(C)):
        b,c=width(i,d,0)
        for u,w,x,y in product(range(b),range(c),range(2**j),range(2**(L-j))):
            want[((t,u,h,x),(t,u,w,h,x,y),(t,w,h,y))]+=1
    assert have==want and all(n==1 for n in have.values())
    return len(have)

def cmul(z,w):
    return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])

def cdiv(z,w):
    n=w[0]**2+w[1]**2
    return ((z[0]*w[0]+z[1]*w[1])/n,(z[1]*w[0]-z[0]*w[1])/n)

def solve(a,r,z):
    for _ in range(75):
        v=(D(1),D(0))
        for j in range(r-1):
            v=cmul(v,z)
        p=cmul(v,z)
        h=cdiv((a*z[0]-1+p[1],a*z[1]-p[0]),(a+r*v[1],-r*v[0]))
        z=(z[0]-h[0],z[1]-h[1])
        if max(map(abs,h))<D("1e-92"):
            return (z[0]+1,z[1])
    raise AssertionError("candidate root did not converge")

def dcos(t):
    s=v=D(1)
    for k in range(1,120):
        v*= -(t*t)/((2*k-1)*(2*k))
        s+=v
        if abs(v)<D("1e-92"):
            return s
    raise AssertionError("candidate cosine did not converge")

def proposal(a,r):
    # Decimal Newton/cosine only propose K. Integer convolution and transport are exact.
    with localcontext() as ctx:
        ctx.prec=108
        z=[(D(1)/a,D(1)/(D(a)**(r+1)))]
        if r>1:
            scale=a**(1/(r-1))
            for j in range(r-1):
                angle=(2*j*pi-pi/2)/(r-1)
                z.append((D(scale*cos(angle)),D(scale*sin(angle))))
        C={0:1}
        for v in z:
            p,q=solve(D(a),r,v)
            theta=abs(atan2(float(q),float(p)))
            rho=(p*p+q*q).sqrt()
            if p<=0:
                continue
            N=ceil_float(pi/theta)+5
            E=dcos(D(PI)/N)*2
            H=512*D(N**4)*max(D(1),rho)**(N+2)
            v,w=D(0),D(1)
            K={}
            for j in range(N-1):
                K[j]=int(H*w+D("0.5"))
                H/=rho
                v,w=w,E*w-v
            assert min(K.values())>0
            C=poly_mul(C,K)
    return C

def angular_lower(a,r):
    # Certified small-disk contraction. Bounds hold for the complex root
    # z=1/a+i*z**r/a near 1/a, and every operation here is rational.
    c=F(1,a); im=F(1,a**(r+1)); R=2*im
    assert (c+R)**r/a<=R
    L=r*(c+R)**(r-1)/a
    assert L<1
    err=R*L
    assert 1+c-err>0
    theta_bar=(im+err)/(1+c-err)  # atan(x) <= x for x>=0
    lo,_=pi_interval(F(1,10**18))
    x=lo/theta_bar
    return -(-x.numerator//x.denominator)-(2*r+2)

def run():
    data=[]
    for r,a in [(1,2),(1,8),(1,20),(2,4),(2,8),(3,8),(4,16)]:
        G=catalyst_family(a,r); lower=angular_lower(a,r)
        row=dict(a=a,r=r,any_catalyst_log2_lower=lower)
        if (r,a)!=(4,16):
            row.update(grouped(G,proposal(a,r)))
            assert lower<=max(row["catalyst_log2_floor"])
        else:
            A,B,u,v=packet_polys(G)
            row.update(source_calls=sum(A.values()),target_calls=sum(B.values()),source_dims=u,target_dims=v)
        data.append(row)
    alt=literal({0:1,1:-1,2:1},{0:1,1:1})
    assert alt>1000
    return dict(fixed_families=data,literal_trace_terms=alt)

if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
