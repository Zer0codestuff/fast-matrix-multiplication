#!/usr/bin/env python3
"""Variable quadratic graph + all permanent A,C zeros and chosen B support zeros."""
from free_quadratic import *
from two_corner_shifts import rminor


def choose(S,fn):
    if S is None:return None
    x,V=S
    if not fn(x):
        x=next((add(x,z)for z in V if fn(add(x,z))),None)
        if x is None:return None
    v=next((z for z in V if z[0]or z[1]),None)
    if v is None:return x
    a,b=x[:2];c,d=v[:2]
    if not c:
        for y in range(1,5):
            t=(y*y-a*a-4*b)/(4*d);z=add(x,scale(v,t))
            if fn(z):return z
    else:
        for y in range(7):
            denom=4*d-2*y*c
            if denom:
                t=(2*y*a+y*y-4*b)/denom;z=add(x,scale(v,t))
                if z[0]+y and fn(z):return z
    raise AssertionError('counted all exclusions')


def abc(B):
    # Coefficient in H=lambda I + mu [[0,b],[1,a]].
    v,r=B
    return v[0]+v[3],v[2],v[3],v[1]

def dc(B,a,b):
    u,v,w,z=abc(B)
    return u,v+a*w+b*z


def linear_constraints(S,nvar):
    X,V=S;R=tuple(null(list(zip(*V)),len(X)))
    return [(tuple(w)+(Q(0),)*(nvar-2),dot(w,X))for w in R]


def bank(A,B,C,I,J,K,n):
    # A and C selected labels really are permanently invisible: their literal
    # core factors vanish and the exterior evaluation on the whole graph is zero.
    if any(any(A[i][1])for i in I) or any(any(C[i][1])for i in K):return None
    U=[(tuple(C[i][0][::2]),tuple(C[i][0][1::2]))for i in K]
    V=[(tuple(A[i][0][1::2]),tuple(-x for x in A[i][0][::2]))for i in I]
    S=params(U,V,n)
    if S is None:return None
    Z=[B[i]for i in J];M=[b for a,b in Z];I0,_=rminor(M);k=len(I0)
    if k>2:return None
    L=[(lin([a for a,b in Z],x),(Q(0),)*(n*n))for x in null(list(zip(*M)),len(M))]
    if k==0:
        a,b=guarantee(S);T=quadratic(U,V,n,a,b)
        if T is None:return None
        H=[(Q(0),Q(0))]*(n*n)
    elif k==1:
        P=Z[I0[0]];pa,p0,p1,p2=abc(P)
        if pa and all(not abc(x)[0]for x in L):
            a,b=guarantee(S);T=quadratic(U,V,n,a,b)
            if T is None:return None
            H=[(v/pa,Q(0))for v in P[1]]
        else:
            G=linear_constraints(S,3)
            for x in L:
                q,p0x,p1x,p2x=abc(x);G.append(((p1x,p2x,q),-p0x))
            D=affine_v2(G,3);T0=choose(D,lambda x:dot((p1,p2,pa),x)+p0)
            if T0 is None:return None
            a,b,t=T0;T=quadratic(U,V,n,a,b)
            if T is None:return None
            q0,q1=dc(P,a,b);f=t*q0+q1;assert f
            H=[(v*t/f,v/f)for v in P[1]]
    else:
        G=linear_constraints(S,2);P,Q0=[Z[i]for i in I0]
        for x in L:
            q,p0,p1,p2=abc(x)
            if q:return None
            G.append(((p1,p2),-p0))
        def det(x):
            a,b=x;s,t=dc(P,a,b);u,v=dc(Q0,a,b);return s*v-t*u
        D=affine_v2(G,2);xx=choose(D,det)
        if xx is None:return None
        a,b=xx;T=quadratic(U,V,n,a,b)
        if T is None:return None
        H=dense_rank([(dc(P,a,b),P[1]),(dc(Q0,a,b),Q0[1])],2,n*n,(0,1));assert H is not None
    assert all(all(dot(v,dc(B[j],a,b))==r for v,r in zip(H,B[j][1]))for j in J)
    return a,b,T,H,k


def fixture():
    rng=random.Random(31071);out=0;z=0
    for n in range(2,7):
        for q in range(4):
            if n%2:fa,fb=Q(1),Q(0)
            else:fa,fb=Q(rng.randrange(-2,3)),Q(rng.randrange(-5,5))
            E0=eye(n);T0=[]
            for k in range(0,n-1,2):T0.extend((E0[k+1],add(scale(E0[k],fb),scale(E0[k+1],fa))))
            if n%2:T0.append(E0[-1])
            T=conjugate(T0,rng);V=transpose(T)
            def r():return tuple(Q(rng.randrange(-2,3))for i in range(n))
            A=[];C=[];B=[]
            for h in range(q+1):
                x=r();y=tx(V,x);A.append((tuple(z for t,w in zip(y,x)for z in (-t,w)),(Q(0),)*(n*n)))
                x=r();y=tx(T,x);C.append((tuple(z for row in zip(x,y)for z in row),(Q(0),)*(n*n)))
            for B_rank in (0,1,2):
                B=[]
                for h in range(q+2):
                    # Fill a known linear B encoder with 0,1,2 independent coefficient rows.
                    a,b=Q(rng.randrange(-3,4)),Q(rng.randrange(-3,4));x=(a,Q(0),b,Q(0));f=tuple((a if j==0 else b if j==1 else Q(0))if j<B_rank else Q(0)for j in range(n*n))
                    B.append((x,f))
                O=bank(A,B,C,range(len(A)),range(len(B)),range(len(C)),n);assert O is not None,(n,q,B_rank);out+=1
                if B_rank==2:
                    B0=(*B,((Q(1),Q(0),Q(0),Q(0)),tuple(Q(j==2)for j in range(n*n))))
                    if len(subspace([f for u,f in B]))==2:
                        assert bank(A,B0,C,range(len(A)),range(len(B0)),range(len(C)),n) is None;z+=1
    return dict(permanent_bank_positive=out,rank3_rejected=z)

if __name__=='__main__':print(json.dumps(fixture(),sort_keys=True))
