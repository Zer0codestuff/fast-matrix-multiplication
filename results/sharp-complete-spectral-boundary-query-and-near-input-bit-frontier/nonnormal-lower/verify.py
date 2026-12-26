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
def cyclicmul(a,b):
    p=len(a);c=[F() for _ in range(p)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[(i+j)%p]+=x*y
    return c
for q in range(1,30):
    p=2*q+1
    for r in (F(1,2),F(31,32)):
        a=[F(1,p)]+[F() for _ in range(p-1)]
        for k in range(1,q+1):
            a[k]=r**k/p;a[-k]=r**k/p
        for b in range(q+1):
            ck(p*a[(-b)%p]==r**b,"literal_discrete_poisson_moment")
        ck(p*cyclicmul(a,a)[0]==(1+2*sum(r**(2*k) for k in range(1,q+1)))/p,"literal_discrete_poisson_l2")
def cheb(k,x):
    a=1;b=x
    if k==0:return F(a)
    for _ in range(1,k):a,b=b,2*x*b-a
    return b
def kron(A,B):
    return [[a*b for a in row for b in brow] for row in A for brow in B]
def mpow(A,k):
    R=eye(len(A))
    for _ in range(k):R=mm(R,A)
    return R
def matrix_realify(A):
    return [[Z(a.r) for a in row]+[Z(-a.i) for a in row] for row in A]+[[Z(a.i) for a in row]+[Z(a.r) for a in row] for row in A]
for q in range(1,5):
    # Independent rational unit-circle interpolation checks, not a discretized root of unity proof.
    r=F(1,2);nodes=[circle(F(j+1,q+3)) for j in range(q+1)]
    Cmat=[[Z(cheb(a,z.r)) for z in nodes] for a in range(q+1)]
    coeff=[u[0].r/2 for u in mm(inv(Cmat),[[Z(r**a)] for a in range(q+1)])]
    nodes=nodes+[z.cj() for z in nodes];alpha=coeff+coeff
    p=len(nodes);h=2+q%2;gamma=F(1,16+q)
    S=[[Z(1),Z(gamma)],[Z(),Z(1)]]
    Sinv=inv(S);G=mm(star(S),S)
    R0=kron([list(row) for row in zip(*Sinv)],eye(h));Ri=inv(R0)
    u=[[Z(rng.randint(-2,3),rng.randint(-2,3))] for i in range(h)]
    Q=mm(u,star(u))
    total={(a,b):[[sum(t*t*z.cj()**a*z**b for z,t in zip(nodes,alpha))*v for v in row] for row in Q] for a in range(q+1) for b in range(q+1)}
    for a in range(q+1):
        ck(sum(t*z**a for z,t in zip(nodes,alpha))==r**a,"literal_rational_complex_moment")
    for j in range(p):
        for l in range(j+1,p):
            B=mm(mm(S,diag([nodes[j],nodes[l]])),Sinv)
            ck(mm(B,S)==mm(S,diag([nodes[j],nodes[l]])),"literal_pair_similarity")
            a=Z(alpha[j]*alpha[l]/gamma)
            Deig=[[Z() if s==t else a*Q[i][k] for t in range(2) for k in range(h)] for s in range(2) for i in range(h)]
            W=mm(mm(star(Ri),Deig),Ri)
            eq(mm(mm(star(R0),W),R0),Deig,"literal_physical_to_eigen_wishart_translation")
            ck(W==star(W),"literal_hermitian_signed_translation")
            BP=[mpow(B,a) for a in range(q+1)]
            for a in range(q+1):
                for b in range(q+1):
                    Cblock=mm(star(BP[a]),BP[b])
                    raw=[[sum(Cblock[s][t]*W[s*h+i][t*h+k] for s in range(2) for t in range(2)) for k in range(h)] for i in range(h)]
                    target=[[alpha[j]*alpha[l]*(nodes[j].cj()**a*nodes[l]**b+nodes[l].cj()**a*nodes[j]**b)*v for v in row] for row in Q]
                    eq(raw,target,"literal_cross_moment_translation")
                    total[a,b]=[[x+y for x,y in zip(row,rb)] for row,rb in zip(total[a,b],raw)]
            # Realification actual power application and inner products.
            g=[[Z(rng.randint(-2,3),rng.randint(-2,3))] for _ in range(2)]
            x=mm(BP[q],g);BR=matrix_realify(B)
            gr=[[Z(v[0].r)] for v in g]+[[Z(v[0].i)] for v in g]
            xr=mm(mpow(BR,q),gr)
            ck(xr==[[Z(v[0].r)] for v in x]+[[Z(v[0].i)] for v in x],"literal_realification_power")
    for a in range(q+1):
        for b in range(q+1):
            eq(total[a,b],[[r**(a+b)*v for v in row] for row in Q],"literal_full_planted_gram_shift")
            # Large scalar subtraction at an existing label.
            z=nodes[0];subtracted=[[x-z.cj()**a*z**b*v for x,v in zip(row,qr)] for row,qr in zip(total[a,b],Q)]
            eq(subtracted,[[(r**(a+b)-z.cj()**a*z**b)*v for v in row] for row in Q],"literal_planted_minus_existing_label")
for q in range(1,40):
    p=2*q+1;h=q+1;n=100*p*p*h
    L=n//(2*p*p)
    m0=n-1-L*p*p
    ck(L>=4*h+4 and m0>=n//4,"literal_repetition_dimension_guard")
    for r in (F(1,2),F(31,32)):
        S2=(1+2*sum(r**(2*k) for k in range(1,q+1)))/p
        ck(S2<=F(3,p)/(1-r),"literal_interpolation_l2_guard")
        gamma=F(1,8)
        # Exact scalar upper bound on the sum of independent score variances,
        # omitting common ||xi||^4.
        bound=S2*S2/(gamma*gamma*(L-2*h-1))+F(1,m0-h-1)
        ck(bound<=F(40,n)/(gamma*gamma*(1-r)**2),"literal_allocation_variance_bound")
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
