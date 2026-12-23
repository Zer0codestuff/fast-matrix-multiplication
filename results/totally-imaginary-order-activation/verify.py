from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
from random import Random
import json

def det(M):
    M = [list(map(Q,row)) for row in M]
    n = len(M); d = Q(1)
    for i in range(n):
        k = next((k for k in range(i,n) if M[k][i]), None)
        if k is None: return Q(0)
        if k != i: M[k], M[i] = M[i], M[k]; d = -d
        c = M[i][i]; d *= c
        for k in range(i+1,n):
            v = M[k][i]/c
            for j in range(i+1,n): M[k][j] -= v*M[i][j]
    return d

def inverse(M):
    n=len(M)
    X=[list(map(Q,r))+[Q(i==j) for j in range(n)] for i,r in enumerate(M)]
    for i in range(n):
        k=next(k for k in range(i,n) if X[k][i])
        X[k],X[i]=X[i],X[k]; p=X[i][i]; X[i]=[v/p for v in X[i]]
        for k in range(n):
            if k!=i:
                p=X[k][i]; X[k]=[a-p*b for a,b in zip(X[k],X[i])]
    return [r[n:] for r in X]

def unit(n,i): return [int(j==i) for j in range(n)]
def transpose(M): return list(map(list,zip(*M)))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mat(A,v): return [dot(row,v) for row in A]

def octonion():
    U=[unit(8,i) for i in range(8)]
    half=[[Q(i in inds,2) for i in range(8)]
          for inds in [(0,1,2,4),(0,1,3,7),(0,1,5,6),(1,2,3,5)]]
    for inds in combinations(range(8),4):
        bs=[U[j] for j in inds]+half
        V=transpose(bs)
        if abs(det(V))==Q(1,16): break
    else: raise AssertionError("octonion basis")
    W=inverse(V)
    T={(i,0):(i,1) for i in range(8)} | {(0,i):(i,1) for i in range(8)}
    T.update({(i,i):(0,-1) for i in range(1,8)})
    for r in range(7):
        a,b,c=(r%7+1,(r+1)%7+1,(r+3)%7+1)
        for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]:
            assert (i,j) not in T
            T[i,j]=(k,1); T[j,i]=(k,-1)
    assert len(T)==64
    def mul(a,b):
        v=[Q(0)]*8
        for i,j in product(range(8),repeat=2):
            k,s=T[i,j]; v[k]+=s*a[i]*b[j]
        return v
    for a,b in product(U,repeat=2):
        assert all(v.denominator==1 for v in mat(W,mul(a,b)))
    for a,b in product(bs,repeat=2):
        assert all(v.denominator==1 for v in mat(W,mul(a,b)))
    # Exact coefficients of the composition identity in independent input coordinates.
    norm=Counter()
    for i,j,k,l in product(range(8),repeat=4):
        t1,s1=T[i,j]; t2,s2=T[k,l]
        key=(*sorted((i,k)),*sorted((j,l)))
        if t1==t2: norm[key]+=s1*s2
    for i,k in combinations(range(8),2):
        for j in range(8): assert norm[i,k,j,j]==0 and norm[j,j,i,k]==0
        for j,l in combinations(range(8),2): assert norm[i,k,j,l]==0
    assert all(norm[i,i,j,j]==1 for i,j in product(range(8),repeat=2))
    G=[[2*dot(a,b) for b in bs] for a in bs]
    assert all(x.denominator==1 for r in G for x in r)
    assert all(G[i][i]%2==0 for i in range(8)) and det(G)==1
    return {"basis_half_index":16, "products":128,
            "norm_positions":36**2, "gram_determinant":int(det(G))}

def factors(n):
    n=abs(n); p=2; out=[]
    assert n
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: out.append(n)
    return out

def crt(vals):
    M=1; v=0
    for p,r in vals:
        v+=M*((r-v)*pow(M,-1,p)%p); M*=p
    return v

def egcd(a,b):
    if b==0: return (1 if a>0 else -1,0,abs(a))
    s,t,g=egcd(b,a%b)
    return t,s-(a//b)*t,g

def q(v): return dot(*v)
def pair(v,w): return dot(v[0],w[1])+dot(v[1],w[0])

def actions(n,V):
    def linear(U):
        T=transpose(inverse(U))
        assert all(v.denominator==1 for r in T for v in r)
        for i,(x,y) in enumerate(V): V[i]=(mat(U,x),list(map(int,mat(T,y))))
    def skew(A,upper=True):
        assert all(A[i][i]==0 for i in range(n))
        assert all(A[i][j]+A[j][i]==0 for i,j in product(range(n),repeat=2))
        for i,(x,y) in enumerate(V):
            if upper: V[i]=([a+b for a,b in zip(x,mat(A,y))],y)
            else: V[i]=(x,[a+b for a,b in zip(y,mat(A,x))])
    def shear(i,j,c):
        assert i!=j
        U=[unit(n,k) for k in range(n)]; U[i][j]=c; linear(U)
    def swap(): V[:]=[(y,x) for x,y in V]
    return linear,skew,shear,swap

def cancel(V):
    n=len(V[0][0]); linear,skew,shear,swap=actions(n,V)
    assert q(V[0])==q(V[1])==0 and pair(*V)==1
    if not any(V[0][0]): swap()
    bad=factors(gcd(*V[0][0]))
    C=crt([(p,int(not any(t%p for t in V[0][1][1:]))) for p in bad])
    shear(0,1,C)
    x,y=V[0]
    assert all(any(v%p for v in y[1:]) for p in bad)
    if x[0]==0:
        j=next(j for j in range(1,n) if x[j]); M=1
        for p in bad: M*=p
        shear(0,j,M)
    x,y=V[0]; ps=factors(x[0]); desired={}
    for p in ps:
        vals={}
        if not any(u%p for u in x):
            j=next(j for j in range(1,n) if y[j]%p)
            i=next(i for i in range(1,n) if i!=j)
            vals[tuple(sorted((i,j)))]=1
        desired[p]=vals
    A=[[0]*n for _ in range(n)]
    for i,j in combinations(range(1,n),2):
        A[i][j]=crt([(p,desired[p].get((i,j),0)) for p in ps]); A[j][i]=-A[i][j]
    skew(A)
    assert gcd(*V[0][0])==1
    for j in range(2,n):
        x,y=V[0]
        c=crt([(p,int(x[1]%p==0 and j==next(k for k in range(2,n) if x[k]%p)))
               for p in ps])
        shear(1,j,c)
    x,y=V[0]; a,b,g=egcd(x[0],x[1]); assert g==1
    U=[unit(n,k) for k in range(n)]; U[0][:2]=[a,b]; U[1][:2]=[-x[1],x[0]]
    linear(U)
    for j in range(2,n): shear(j,0,-V[0][0][j])
    x,y=V[0]; assert x==unit(n,0) and y[0]==0
    A=[[0]*n for _ in range(n)]
    for j in range(1,n): A[j][0]=-y[j]; A[0][j]=y[j]
    skew(A,False)
    x,y=V[1]; assert y[0]==1
    A=[[0]*n for _ in range(n)]
    for j in range(1,n): A[j][0]=-x[j]; A[0][j]=x[j]
    skew(A)
    x,y=V[1]; assert not any(x)
    U=[unit(n,k) for k in range(n)]; U[0]=y; linear(U)
    assert V==[(unit(n,0),[0]*n),([0]*n,unit(n,0))]
    return len(ps),len(bad)

def cancellation():
    rnd=Random(62026); cases=width=bad=0
    for n in (3,4,5):
        cases_here=[]
        for j in range(1,n):
            cases_here.append(([30]+[0]*(n-1),unit(n,j)))
            cases_here.append(([0]*n,unit(n,j)))
        for x,y in cases_here:
            j=next(j for j,c in enumerate(y) if c)
            b,c=cancel([(x,y),(unit(n,j),[0]*n)])
            cases+=1; width+=b; bad+=c
        for _ in range(28):
            V=[(unit(n,0),[0]*n),([0]*n,unit(n,0))]
            linear,skew,shear,swap=actions(n,V)
            for _ in range(7):
                i,j=rnd.sample(range(n),2); c=rnd.randrange(-3,4)
                if rnd.randrange(3)==0: shear(i,j,c)
                else:
                    A=[[0]*n for _ in range(n)]
                    A[i][j]=c; A[j][i]=-c; skew(A,bool(rnd.getrandbits(1)))
            b,c=cancel(V); cases+=1; width+=b; bad+=c
    return {"integral_pairs":cases,"crt_constrained_primes":width,"nonprimitive_x_primes":bad}

def conductor():
    # A finite quotient of Z[ci] in the full Gaussian ring. Images of both
    # directions in a congruence shear preserve precisely the suborder lattice.
    n=0
    for c in (2,3,4,6,9,10):
        for q in (2,3,5):
            N=c*q
            for a,b,x,y in product(range(3),repeat=4):
                z=(a,N*b); v=(x,c*y)
                for sign in (-1,1):
                    vin=(v[0]+sign*z[0]*x,v[1]+sign*z[1]*x)
                    assert vin[1]%c==0
                    assert (vin[0]-sign*z[0]*x,vin[1]-sign*z[1]*x)==v
                    n+=1
    return n

def trace_prefix():
    checks=0
    for m in (1,2,4,8,12):
        n=2*m+2
        p=[unit(n,i) for i in range(m+1)]
        q=[unit(n,i+m+1) for i in range(m+1)]
        A=[[u+v for u,v in zip(p[i],q[i])] for i in range(1,m+1)]
        B=[[p[i][j]+q[0][j]+sum(a[j] for a in A[:i-1]) for j in range(n)]
           for i in range(1,m+1)]
        V=[[1]*n]+A+B+[p[0]]
        assert abs(det(V))==1
        weights=[1]*(m+1)+[-1]*(m+1)
        def walk(r,k):
            if r==0: yield ()
            else:
                for i in range(n):
                    deg=0 if i==0 else 2 if i==n-1 else 1
                    if deg<=k:
                        for rem in walk(r-1,k-deg): yield (i,*rem)
        for arity in (2,3,5,9):
            for word in walk(arity+1,2):
                live=[i for i in word if i]
                if not live: expected=0
                elif len(live)==1: expected=int(live[0]==n-1)
                else: expected=int(abs(live[0]-live[1])==m)
                moment=sum(weights[j]*prod(V[i][j] for i in word) for j in range(n))
                assert moment==expected,(n,arity,word)
                checks+=1
    return checks

def prod(it):
    v=1
    for x in it: v*=x
    return v

print(json.dumps({"octonion":octonion(), "cancellation":cancellation(),
                  "conductor_congruences":conductor(), "ordered_trace_prefix":trace_prefix()},
                 sort_keys=True, indent=2))
