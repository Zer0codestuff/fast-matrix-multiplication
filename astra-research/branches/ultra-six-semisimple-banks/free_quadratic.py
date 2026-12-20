#!/usr/bin/env python3
"""Complete two-sided support constraints while choosing the quadratic."""
from semisimple import *
from quadratic_completion_min import quadratic
from two_corner_shifts import affine_v2
from shifted_guard import roots


def params(A,B,n):
    P=consistent(A,n);Qc=consistent(B,n)
    if P is None or Qc is None:return None
    if any(dot(y,v)!=dot(x,z)for x,y in zip(*P)for v,z in zip(*Qc)):return None
    def forced(P):
        U,V=P;w=(Q(0),)*n
        return (*U,*V),tuple((y,w,w)for y in V)+tuple((w,y,x)for x,y in zip(U,V))
    U,F=forced(P);V,G=forced(Qc);W=[]
    def rule(c,a,b):
        if a or b or c:W.append(((a,b),-c))
    for X,Z in ((U,F),(V,G)):
        C=tuple(tuple(s[h]for s in Z)for h in range(3))
        for q in null(tuple(zip(*X)),len(X)):
            if X:
                for c,a,b in zip(*(lin(u,q)for u in C)):rule(c,a,b)
    for x,f in zip(U,F):
        for z,g in zip(V,G):
            c,a,b=(dot(s,z)-dot(x,t)for s,t in zip(f,g))
            rule(c,a,b)
    return affine_v2(W,2)


def guarantee(P):
    if P is None:return None
    x,B=P
    if not B:return tuple(x)
    if len(B)==2:return Q(1),Q(0)
    a,b=x;c,d=B[0]
    if not c:
        tau=(1-a*a-4*b)/(4*d);return a,b+d*tau
    for y in range(4):
        z=4*d-2*y*c
        if not z:continue
        t=(2*y*a+y*y-4*b)/z;p=a+c*t;q=b+d*t
        if p+y:
            assert p*p+4*q==(p+y)**2
            return p,q
    raise AssertionError('counted all excluded parameters')


def parameter_options(X):
    if X is None:return ()
    x,Y=X
    if not Y:return (tuple(x),)
    if len(Y)==2:
        S=[Q(0),Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2)]
        C=[(Q(0),Q(0)),(Q(0),Q(-1)),(Q(0),Q(2)),(Q(1),Q(1))]
        C.extend((a+b,-a*b)for a in S for b in S)
        return tuple(dict.fromkeys(C))
    a,b=x;u,v=Y[0];U=[Q(0),Q(1),Q(-1),Q(2),Q(-2),Q(3),Q(-3),Q(1,2),Q(-1,2)]
    U.extend(sorted(roots((u*u,2*a*u+4*v,a*a+4*b))) if u else (-(a*a+4*b)/(4*v),))
    W=[g for t in U for g in [(a+u*t,b+v*t)]]
    return tuple(dict.fromkeys((guarantee(X),*W)))


def complete(A,B,n):
    P=params(A,B,n)
    if P is None:return None
    a,b=guarantee(P);T=quadratic(A,B,n,a,b)
    if P[1]:assert T is not None
    return None if T is None else(a,b,T)


def all_templates(A,B,n,cap=0):
    P=params(A,B,n);U=[];seen=set()
    for a,b in parameter_options(P):
        T=quadratic(A,B,n,a,b)
        if T is not None and T not in seen:
            seen.add(T);U.append((a,b,T))
            if cap and len(U)>=cap:break
    return U


def fixture():
    rng=random.Random(440198);ok=no=0;plane=line=point=0
    for n in range(2,8):
        for j in range(32):
            a=Q(rng.randrange(-5,6));b=Q(rng.randrange(-3,4));p=(a,b);E=eye(n);A0=[]
            if n%2:
                t=Q(rng.randrange(-4,5));u=Q(rng.randrange(-4,5));a,b=t+u,-t*u;last=t
            else:last=0
            for i in range(0,n-1,2):A0.extend((E[i+1],add(scale(E[i],b),scale(E[i+1],a))))
            if n%2:A0.append(scale(E[-1],last))
            T=conjugate(A0,rng);X=transpose(T)
            def entry(S,k):
                Z=[tuple(Q(rng.randrange(-2,3))for _ in range(n))for h in range(k)]
                return [(z,tx(S,z))for z in Z]
            A,B=entry(T,j%(n+1)),entry(X,(3*j)%(n+1));P=params(A,B,n);assert P is not None
            m=len(P[1]);count=(point,line,plane);point,line,plane=tuple(v+int(i==m)for i,v in enumerate(count))
            assert complete(A,B,n)is not None,(n,j,P);ok+=1
    E=eye(3);T=(E[1],E[2],(Q(0),)*3);assert complete(list(zip(E,T)),[],3)is None;no+=1
    A=[(E[0],E[1])];B=[(E[1],E[2])];assert complete(A,B,3)is None;no+=1
    # An affine line with no nonzero split value at its listed base point still succeeds.
    for bits in range(64):
        a=(Q(bits%5)-2,Q((bits//3)%7)-2);b=(Q((bits//2)%7)-3,Q((bits//7)%6)-3)
        if not any(b):continue
        x,y=guarantee((a,(b,)));assert droot(x*x+4*y)
    return dict(positive=ok,negative=no,zero_dimensional=point,one_dimensional=line,two_dimensional=plane)

if __name__=='__main__':print(json.dumps(fixture(),sort_keys=True))
