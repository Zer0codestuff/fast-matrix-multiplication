#!/usr/bin/env python3
"""Exact F2 product-path census for all F4 linear functionals."""
from fractions import Fraction
from itertools import product
from collections import Counter

def f2_compose(A,B,m,n,p):
    L=0
    for i in range(m):
        for j in range(p):
            z=0
            for k in range(n):
                z^=((A>>(i*n+k))&(B>>(k*p+j)))&1
            L|=z<<(i*p+j)
    return L

def paths(widths,nonzero=False):
    out=Counter({i:1 for i in range(int(nonzero),1<<(widths[0]*widths[1]))})
    for j in range(1,len(widths)-1):
        m,n,p=widths[0],widths[j],widths[j+1]
        O=Counter()
        for A,k in out.items():
            for B in range(int(nonzero),1<<(n*p)):
                O[f2_compose(A,B,m,n,p)]+=k
        out=O
    return out

def field4_func(c, x):
    z=0
    for i,a in enumerate(c):
        if x>>i&1:z^=a
    return z

def rank1_control(w):
    a,d=w[0],w[-1]
    dim=a*d
    P=paths(w);tot=sum(P.values());lo=Fraction(1,2)
    for b in w[1:-1]:lo*=1-Fraction(1,2**b)
    N=0
    for c in product(range(4),repeat=dim):
        if not any(c):continue
        k=sum(t for x,t in P.items()if field4_func(c,x))
        assert Fraction(k,tot)>=lo
        N+=1
    Q=paths(w,True);tot2=sum(Q.values());q=1<<a
    u=Fraction(q-1)
    for b,c in zip(w,w[1:]):
        kap=Fraction((1<<((b-1)*c))-1,(1<<(b*c))-1)
        assert kap>=Fraction(3,4*(1<<c))
        u*=1-kap
    assert Fraction(tot2-Q[0],tot2)<=u
    print('widths',w,'all nonzero F4 functionals',N,'F2 products',tot,
          'certified hit lower',lo,'nonzero full product',Fraction(tot2-Q[0],tot2))

def path_pair_control():
    P=paths((2,3,2));Q=paths((2,2,2))
    n=sum(P.values())*sum(Q.values())
    L=max(P)*max(Q)
    assert L==225
    K=0; minimum=Fraction(1)
    # Binary matrices encoded by row-major bits. Tr(P C Q), with C over F4.
    for C in product(range(4),repeat=4):
        if not any(C):continue
        z=0
        for P0,cnt in P.items():
            for Q0,cnt2 in Q.items():
                W=f2_compose(Q0,P0,2,2,2)
                Wt=((W&1)|(W&8)|((W&2)<<1)|((W&4)>>1))
                z+=cnt*cnt2*bool(field4_func(C,Wt))
        minimum=min(minimum,Fraction(z,n));K+=1
    bound=Fraction(7,16)*Fraction(3,8)
    assert minimum>=bound
    print('F4 nonzero masked pair controllers',K,'native path pairs',n,
          'observed minimum exact',minimum,'predicted lower',bound)

if __name__=='__main__':
    for w in [(2,2),(2,2,2),(2,3,2),(2,2,2,2),(2,3,3,2),(2,2,3)]:rank1_control(w)
    path_pair_control()

def f4mul(a,b):
    z=0
    if b&1:z^=a
    if b&2:
        x=a<<1
        if x&4:x^=7
        z^=x
    return z

def xor(xs):
    z=0
    for x in xs:z^=x
    return z

def scal(a,M):
    return tuple(tuple(f4mul(a,x)for x in t)for t in M)

def plus(M,N):
    return tuple(tuple(a^b for a,b in zip(r,s))for r,s in zip(M,N))

def eye(n):
    return tuple(tuple(int(i==j)for j in range(n))for i in range(n))

def prod(M,N):
    return tuple(tuple(xor(f4mul(a,b)for a,b in zip(u,v))for v in zip(*N))for u in M)

def rank4(M, want_inverse=False):
    M=[list(r)for r in M];m=len(M);n=len(M[0]);k=0
    C=[list(r)for r in eye(m)]
    pivots=[]
    for i in range(n):
        j=next((j for j in range(k,m)if M[j][i]),None)
        if j is None:continue
        M[k],M[j]=M[j],M[k];C[k],C[j]=C[j],C[k]
        a=next(a for a in range(1,4)if f4mul(a,M[k][i])==1)
        M[k]=[f4mul(a,x)for x in M[k]];C[k]=[f4mul(a,x)for x in C[k]]
        for l in range(m):
            if l==k or not M[l][i]:continue
            a=M[l][i]
            M[l]=[x^f4mul(a,y)for x,y in zip(M[l],M[k])]
            C[l]=[x^f4mul(a,y)for x,y in zip(C[l],C[k])]
        pivots.append(i);k+=1
    if want_inverse:
        assert k==m==n 
        return tuple(tuple(r)for r in C)
    return k,pivots

def kron(M,N):
    return tuple(tuple(f4mul(a,b)for a in r for b in s)for r in M for s in N)

def trans(M):
    return tuple(zip(*M))

def descent_control():
    p,b=2,3;n=p*b
    M=tuple(tuple(int(i==j or j==(i+2) and i<4 or (i,j)==(1,5))
                  for j in range(n))for i in range(n))
    L=((1,2),(1,3));R=((1,2,1),(0,1,3),(0,0,1))
    chart=prod(kron(L,trans(R)),M)
    assert any(x>=2 for r in chart for x in r)
    chart_inv=rank4(chart,True);M_inv=rank4(M,True)
    E=[tuple(tuple(int((i,j)==(r,s))for j in range(p))for i in range(p))
       for r,s in product(range(p),repeat=2)]
    As=[prod(chart_inv,prod(kron(A,eye(b)),chart))for A in E]
    orig=[prod(M_inv,prod(kron(A,eye(b)),M))for A in E]
    Alg=set();base=set();span0=set()
    for v in product(range(4),repeat=4):
        A=tuple(tuple(xor(f4mul(c,G[i][j])for c,G in zip(v,As))
                      for j in range(n))for i in range(n))
        Alg.add(A)
        if all(x<2 for row in A for x in row):base.add(A)
        if all(x<2 for x in v):
            span0.add(tuple(tuple(xor(f4mul(c,G[i][j])for c,G in zip(v,orig))
                              for j in range(n))for i in range(n)))
    assert len(Alg)==256 and len(base)==16 and base==span0
    P=next(A for A in sorted(base)if prod(A,A)==A and rank4(A)[0]==b)
    piv=rank4(P)[1];U=tuple(tuple(r[i] for i in piv)for r in P)
    W=next(tuple(row+tail for row,tail in zip(U,prod(A,U))) 
           for A in sorted(base)
           if rank4(tuple(row+tail for row,tail in zip(U,prod(A,U))))[0]==n)
    native=rank4(W,True)
    assert all(x<2 for row in native for x in row)
    relative=prod(native,M_inv)
    K=tuple(tuple(relative[i*b+j][x*b+y]for j,y in product(range(b),repeat=2))
            for i,x in product(range(p),repeat=2))
    assert rank4(K)[0]==1
    print('genuinely F4 chart descends to F2: action space',len(Alg),
          'native algebra',len(base),'image dimension',b,'relative sandwich rank',rank4(K)[0])

if __name__=='__main__':
    descent_control()

def zadd(U,V):
    return tuple((U[i] if i<len(U) else 0)^(V[i] if i<len(V) else 0)
                 for i in range(max(len(U),len(V))))

def zprod(U,V):
    if not U or not V:return ()
    return tuple(xor(f4mul(U[i],V[k-i])for i in range(len(U))if 0<=k-i<len(V))
                 for k in range(len(U)+len(V)-1))

def f4power(x,h):
    y=1
    for _ in range(h):y=f4mul(y,x)
    return y

def coeff_t(A,B,k):
    W=()
    for i in range(k+1):
        if i<len(A) and k-i<len(B):
            W=zadd(W,zprod(A[i],B[k-i]))
    return W

def prod_t(A,B):
    return tuple(coeff_t(A,B,k)for k in range(len(A)+len(B)-1))

def repeated_hensel():
    f=(2,1,3,2);g=(1,3,1,1)
    def lin(f):return ((f[0],1),)+tuple((a,)for a in f[1:])
    for m in (2,4,6):
        h=(m & -m);precision=3*h+1
        G=((1,),)
        for _ in range(m):G=prod_t(G,lin(f))
        H=lin(g);P=prod_t(G,H);n=m+1
        A=[G[0]];B=[H[0]]
        cols=[(0,)*i+B[0] for i in range(m)]+[A[0]]
        M=tuple(tuple(v[i] if i<len(v) else 0 for v in cols)for i in range(n))
        W=rank4(M,True)
        for k in range(1,precision):
            D=zadd(P[k],coeff_t(A,B,k))
            assert not any(D[n:])
            C=tuple((D[j] if j<len(D) else 0,)for j in range(n))
            delta=prod(W,C)
            A.append(tuple(v[0]for v in delta[:m]));B.append((delta[m][0],))
        for k in range(precision):
            assert not any(zadd(coeff_t(A,B,k),P[k]))
            assert not any(zadd(A[k],G[k]))
        recover=[]
        for i in range(4):
            a=A[i*h][m-h]
            recover.append(next(x for x in range(4)if f4power(x,h)==a))
        assert tuple(recover)==f
    print('characteristic-2 repeated root lifting: multiplicities 2,4,6, cubic recovered by inverse Frobenius')

if __name__=='__main__':
    repeated_hensel()
