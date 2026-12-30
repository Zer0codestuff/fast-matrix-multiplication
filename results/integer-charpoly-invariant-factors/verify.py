"""Small exact fixtures for adaptive modular block Krylov + local factor lifting.
Deliberately elementary scalar implementations: not an asymptotic benchmark."""
from fractions import Fraction as F
from random import Random
from collections import Counter
import json, math

rng=Random(819421)
stats=Counter()

def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a

def add(a,b,M=0):
    c=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    return trim([x%M for x in c] if M else c)

def neg(a,M=0):return trim([(-x)%M if M else -x for x in a])
def sub(a,b,M=0):return add(a,neg(b,M),M)
def mul(a,b,M=0,n=None):
    if not a or not b:return []
    k=len(a)+len(b)-1 if n is None else min(n,len(a)+len(b)-1)
    c=[0]*k
    for i,x in enumerate(a):
        for j,y in enumerate(b[:max(0,k-i)]):c[i+j]+=x*y
    return trim([x%M for x in c] if M else c)
def scale(a,c,M=0):return trim([(x*c)%M if M else x*c for x in a])
def inv(a,M):return pow(int(a),-1,M) if M else 1/F(a)
def divmodp(a,b,M=0):
    a=trim([x%M for x in a] if M else a); b=trim([x%M for x in b] if M else b); assert b
    q=[0]*max(0,len(a)-len(b)+1); lead=inv(b[-1],M)
    while len(a)>=len(b):
        i=len(a)-len(b); t=a[-1]*lead; t=t%M if M else t
        q[i]=t
        for j,v in enumerate(b):
            a[i+j]-=t*v
            if M:a[i+j]%=M
        a=trim(a)
    return trim(q),a
def rem(a,h,M=0):return divmodp(a,h,M)[1]
def pw(a,k,M=0):
    b=[1]
    while k:
        if k&1:b=mul(a,b,M)
        k//=2
        if k:a=mul(a,a,M)
    return b
def deriv(a,k,M=0):
    c=[a[j]*math.prod(range(j-k+1,j+1)) for j in range(k,len(a))]
    return trim([x%M for x in c] if M else c)
def ev(a,x,M=0):
    z=0
    for c in a[::-1]:z=z*x+c; z=z%M if M else z
    return z
def pmod(a,M):
    return trim([(x.numerator*pow(x.denominator,-1,M))%M if isinstance(x,F) else int(x)%M for x in a])

def imat_mul(A,B,M=0):
    return [[sum(x*y for x,y in zip(row,col))%M if M else sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def trans(A):return [list(x) for x in zip(*A)]

def pmul(A,B,M=0,limit=None,h=None):
    C=[]
    for row in A:
        rr=[]
        for col in zip(*B):
            z=[]
            for x,y in zip(row,col):z=add(z,mul(x,y,M,limit),M)
            if limit is not None:z=trim(z[:limit])
            if h is not None:z=rem(z,h,M)
            rr.append(z)
        C.append(rr)
    return C
def pmat_sub(A,B,M=0,limit=None,h=None):
    C=[[sub(x,y,M) for x,y in zip(a,b)] for a,b in zip(A,B)]
    if limit is not None:C=[[trim(x[:limit]) for x in r] for r in C]
    if h is not None:C=[[rem(x,h,M) for x in r] for r in C]
    return C
def peye(n):return [[[1] if i==j else [] for j in range(n)] for i in range(n)]
def cut(A,m):return [row[:m] for row in A[:m]]

def moments(A,U,V,m,K):
    X=trans([r[:m] for r in U]); Y=[r[:m] for r in V]; out=[]
    for _ in range(K):
        out.append(imat_mul(X,Y));Y=imat_mul(A,Y)
    return out
def mkF(H,M=0):
    m=len(H[0])
    return [[trim([H[k][i][j]%M if M else H[k][i][j] for k in range(len(H))]) for j in range(m)] for i in range(m)]+[[[-1%M if M else -1] if i==j else [] for j in range(m)] for i in range(m)]
def signature(row,shift):
    return max((len(x)-1+shift[j],j) for j,x in enumerate(row) if x)
def redscalar(a,M):
    return a%M if M else a
def unit_scalar(a,M,p):
    return bool(a%p) if M else a!=0

class BadPrime(Exception):pass

def greedy_residual(R,sig,M,p):
    r=len(R); c=len(R[0])
    T=eye(r)
    # Echelon row and expression in original rows, pivot coordinate.
    piv=[]; updates=[None]*r
    for j in sorted(range(r),key=lambda j:sig[j]):
        x=list(R[j]); expr=list(T[j])
        for col,v,src in piv:
            u=x[col]
            if u:
                x=[redscalar(a-u*b,M) for a,b in zip(x,v)]
                expr=[redscalar(a-u*b,M) for a,b in zip(expr,src)]
        cols=[k for k,z in enumerate(x) if unit_scalar(z,M,p)]
        if cols:
            k=cols[0]; v=inv(x[k],M)
            piv.append((k,[redscalar(z*v,M) for z in x],[redscalar(z*v,M) for z in expr]))
            updates[j]=[[0,1] if k==j else [] for k in range(r)]
        else:
            if any(x):raise BadPrime('nonunit residual')
            updates[j]=[[z] if z else [] for z in expr]
    return updates

def pmbasis(Fmat,shift,M,p,order,recursive=True,labels=None):
    # labels are permanent original leading positions, tie breaker.
    r=len(Fmat); labels=list(range(r)) if labels is None else labels
    if order==0:return peye(r),list(shift)
    if order==1:
        R=[[x[0] if x else 0 for x in row] for row in Fmat]
        B=greedy_residual(R,list(zip(shift,labels)),M,p)
        deg=[shift[j]+int(B[j][j]==[0,1]) for j in range(r)]
        return B,deg
    if recursive:
        h=order//2
        B,s=pmbasis([[x[:h] for x in row] for row in Fmat],shift,M,p,h,True,labels)
        Z=pmul(B,Fmat,M,order)
        Z=[[trim(x[h:]) for x in row] for row in Z]
        C,t=pmbasis(Z,s,M,p,order-h,True,labels)
        return pmul(C,B,M),t
    B=peye(r);s=list(shift)
    for l in range(order):
        Z=pmul(B,Fmat,M,l+1)
        R=[[x[l] if len(x)>l else 0 for x in row] for row in Z]
        C=greedy_residual(R,list(zip(s,labels)),M,p)
        s=[s[j]+int(C[j][j]==[0,1]) for j in range(r)]
        B=pmul(C,B,M)
    return B,s

def extract(H,d,M,p):
    m=len(H[0]); Fmat=mkF(H,M)
    B,s=pmbasis(Fmat,[0]*m+[1]*m,M,p,2*d+1)
    D,t=pmbasis(Fmat,[0]*m+[1]*m,M,p,2*d+1,False)
    assert (B,s)==(D,t);stats['pm_recursive_matches']+=1
    sel=[i for i,b in enumerate(s) if b<=d]
    if len(sel)!=m:raise BadPrime("non-generic block projection")
    P=[B[i][:m] for i in sel];Q=[B[i][m:] for i in sel]
    R=[[trim([x[s[i]-j] if 0<=s[i]-j<len(x) else 0 for j in range(s[i]+1)]) for x in B[i][:m]] for i in sel]
    return P,Q,R

def field_inv_poly(a,h,p):
    # polynomial inverse in F_p[t]/h.
    r,s=trim(h),rem(a,h,p); u,v=[],[1]
    while s:
        q,w=divmodp(r,s,p)
        r,s=s,w;u,v=v,sub(u,mul(q,v,p),p)
    assert len(r)==1 and r[0]
    return rem(scale(u,pow(r[0],-1,p),p),h,p)

def field_mat_inverse(A,h,p):
    n=len(A); B=[[rem(x,h,p) for x in r]+peye(n)[i] for i,r in enumerate(A)]
    for k in range(n):
        z=next((i for i in range(k,n) if B[i][k]),None)
        if z is None:raise BadPrime('singular field matrix')
        B[k],B[z]=B[z],B[k]
        u=field_inv_poly(B[k][k],h,p)
        B[k]=[rem(mul(x,u,p),h,p) for x in B[k]]
        for i in range(n):
            if i!=k and B[i][k]:
                u=B[i][k];B[i]=[rem(sub(x,mul(u,y,p),p),h,p) for x,y in zip(B[i],B[k])]
    assert [r[:n] for r in B]==peye(n)
    return [r[n:] for r in B]

def field_pivots(A,g,p):
    B=[[rem(x,g,p) for x in row] for row in A]; m=len(B); rows=list(range(m)); cols=list(range(m)); k=0
    while k<m:
        pivot=next(((i,j) for i in range(k,m) for j in range(k,m) if B[i][j]),None)
        if pivot is None:break
        i,j=pivot; B[k],B[i]=B[i],B[k];rows[k],rows[i]=rows[i],rows[k]
        for r in B:r[k],r[j]=r[j],r[k]
        cols[k],cols[j]=cols[j],cols[k]
        u=field_inv_poly(B[k][k],g,p)
        for i in range(k+1,m):
            if B[i][k]:
                a=rem(mul(B[i][k],u,p),g,p)
                B[i]=[rem(sub(x,mul(a,y,p),p),g,p) for x,y in zip(B[i],B[k])]
        k+=1
    return rows,cols,k

def quotient_inverse_matrix(A,g,h,p,M):
    n=len(A); X=field_mat_inverse(A,g,p)
    C=pmul(A,X,M,h=h)
    I=peye(n)
    for _ in range(1+int(math.ceil(math.log2(max(2,M.bit_length()+len(h)))))):
        if C==I:break
        T=pmat_sub([[scale(x,2,M) for x in row] for row in I],C,M,h=h)
        X=pmul(X,T,M,h=h);C=pmul(A,X,M,h=h)
    assert C==I
    return X
def scalar_inverse(a,g,h,p,M):return quotient_inverse_matrix([[a]],g,h,p,M)[0][0]

def schur(D,rows,cols,k,g,h,p,M):
    B=[[rem(D[i][j],h,M) for j in cols] for i in rows]
    if k==0:return B
    A=[r[:k] for r in B[:k]]; X=quotient_inverse_matrix(A,g,h,p,M)
    return pmat_sub([r[k:] for r in B[k:]],pmul(pmul([r[:k] for r in B[k:]],X,M,h=h),[r[k:] for r in B[:k]],M,h=h),M,h=h)

def lift_factor(D,g,e,p,L):
    rows,cols,k=field_pivots(D,g,p); assert k<len(D)
    gh=pw(g,e+1,p)
    S=schur(D,rows,cols,k,g,gh,p,p)
    ge=pw(g,e,p)
    assert all(not rem(x,ge,p) for r in S for x in r)
    i,j=next((i,j) for i,r in enumerate(S) for j,x in enumerate(r) if x)
    h=list(g);ell=1
    while ell<L:
        ell2=min(2*ell,L);M=p**ell2
        hh=pw(h,e+1,M)
        S=schur(D,rows,cols,k,g,hh,p,M)
        a=S[i][j]
        G=rem(deriv(a,e-1,M),h,M); Gp=rem(deriv(a,e,M),h,M)
        assert all(c%(p**ell)==0 for c in G)
        gi=scalar_inverse(Gp,g,h,p,M)
        delta=neg(rem(mul(G,gi,M),h,M),M)
        h=sub(h,rem(mul(deriv(h,1,M),delta,M),h,M),M)
        # The corrected modulus makes the same derivative vanish, directly recomputed.
        test=schur(D,rows,cols,k,g,pw(h,e+1,M),p,M)[i][j]
        assert not rem(deriv(test,e-1,M),h,M)
        assert rem(deriv(test,e,M),h,M)
        assert pmod(h,p)==g
        stats['factor_Newton_steps']+=1;stats['derivative_residue_checks']+=2
        ell=ell2
    stats['lifted_irreducible_factors']+=1
    if e>1:stats['multiple_root_factor_lifts']+=1
    if len(g)>2:stats['extension_factor_lifts']+=1
    return h

def invert_series(P,d,M,p):
    m=len(P); P0=[[([x[0]] if x and x[0] else []) for x in r] for r in P]
    X=quotient_inverse_matrix(P0,[0,1],[0,1],p,M)
    t=1; I=peye(m)
    while t<d:
        t=min(2*t,d)
        C=pmul(P,X,M,t)
        X=pmul(X,pmat_sub([[scale(x,2,M) for x in row] for row in I],C,M,t),M,t)
    assert pmul(P,X,M,d)==I
    return X

def companion(f):
    n=len(f)-1; A=[[0]*n for _ in range(n)]
    for j in range(n-1):A[j+1][j]=1
    for i in range(n):A[i][-1]=-f[i]
    return A
def block_diag(fs):
    n=sum(len(f)-1 for f in fs); A=[[0]*n for _ in range(n)];i=0
    for f in fs:
        if len(f)==1:continue
        C=companion(f)
        for j,r in enumerate(C):A[i+j][i:i+len(r)]=r
        i+=len(C)
    return A
def similarity(A):
    n=len(A);A=[r[:] for r in A]
    for _ in range(2*n):
        if n<2:break
        i,j=rng.sample(range(n),2); c=rng.choice([-2,-1,1,2])
        A[i]=[x+c*y for x,y in zip(A[i],A[j])]
        for r in A:r[j]-=c*r[i]
    return A

def gcdp(a,b,p):
    a=pmod(a,p);b=pmod(b,p)
    while b:a,b=b,rem(a,b,p)
    return scale(a,pow(a[-1],-1,p),p) if a else []
def powmodp(a,k,h,p):
    a=rem(a,h,p);b=[1]
    while k:
        if k&1:b=rem(mul(a,b,p),h,p)
        k//=2
        if k:a=rem(mul(a,a,p),h,p)
    return b
def irreducible_parts(f,p):
    f=pmod(f,p)
    rad,z=divmodp(f,gcdp(f,deriv(f,1,p),p),p)
    assert not z
    def split(g,d):
        if len(g)-1==d:return [g]
        for _ in range(500):
            a=trim([rng.randrange(p) for _ in range(len(g)-1)])
            b=gcdp(g,sub(powmodp(a,(p**d-1)//2,g,p),[1],p),p)
            if 1<len(b)<len(g):
                c,r=divmodp(g,b,p);assert not r
                return split(b,d)+split(c,d)
        raise BadPrime('tiny factorization failed')
    out=[];h=rad;j=1;x=[0,1]
    while len(h)-1>=2*j:
        a=powmodp(x,p**j,h,p)
        b=gcdp(h,sub(a,x,p),p)
        if len(b)>1:
            out.extend(split(b,j))
            h,r=divmodp(h,b,p);assert not r
        j+=1
    if len(h)>1:out.append(h)
    out=sorted(out,key=lambda g:(len(g),g))
    prod=[1]
    for g in out:prod=mul(prod,pw(g,valuation(f,g,p),p),p)
    assert prod==f
    return [(g,valuation(f,g,p)) for g in out]

def valuation(f,g,p):
    t=pmod(f,p); v=0
    while len(t)>=len(g):
        q,r=divmodp(t,g,p)
        if r:break
        t=q;v+=1
    return v

def center(a,M):return a-M if a>M//2 else a

# Lists of decreasing monic invariant factors (units padded by driver).
def make(specs):
    out=[]
    for a,b,c in specs:
        f=mul(mul(pw([-2,1],a),pw([1,0,1],b)),pw([0,1],c))
        out.append(f)
    n=sum(len(f)-1 for f in out)
    return out+[[1]]*(n-len(out))

def rank_small(A,M=0):
    X=[[v%M if M else F(v) for v in r] for r in A]
    r=0
    for j in range(len(X[0])):
        i=next((i for i in range(r,len(X)) if X[i][j]),None)
        if i is None:continue
        X[r],X[i]=X[i],X[r]
        v=inv(X[r][j],M)
        X[r]=[redscalar(z*v,M) for z in X[r]]
        for i in range(r+1,len(X)):
            v=X[i][j]
            if v:X[i]=[redscalar(a-v*b,M) for a,b in zip(X[i],X[r])]
        r+=1
        if r==len(X):break
    return r
def faddeev(A):
    n=len(A);X=eye(n);tr=[0]
    for k in range(1,n+1):X=imat_mul(A,X);tr.append(sum(X[i][i] for i in range(n)))
    c=[1]
    for k in range(1,n+1):
        v=-sum(c[k-i]*tr[i] for i in range(1,k+1))
        assert v%k==0;c.append(v//k)
    return c[::-1]
def one(fs,p,A=None):
    n=sum(len(f)-1 for f in fs);A=similarity(block_diag(fs)) if A is None else A
    nominal=[1]
    for f in fs:nominal=mul(nominal,f)
    assert nominal==faddeev(A)
    stats['independent_charpoly_coefficients']+=n+1
    U=[[rng.randint(-3,3) for j in range(n)] for i in range(n)]
    V=[[rng.randint(-3,3) for j in range(n)] for i in range(n)]
    gs=[g for g,e in irreducible_parts(fs[0],p)]
    m=n; d=1; H=moments(A,U,V,m,3); recovered={}
    while True:
        d=(n+m-1)//m; m2=(m+1)//2 if m>1 else 0; d2=(n+m2-1)//m2 if m2 else d
        expbits=8+(4*d+3)*(max(1,max(abs(x).bit_length() for r in A for x in r))+n.bit_length()+5)
        M=p;L=1
        while M.bit_length()<expbits:M*=p;L+=1
        hankel=[[H[i+j][a][b] for j in range(d) for b in range(m)] for i in range(d) for a in range(m)]
        nu=sum(len(f)-1 for f in fs[:m])
        if rank_small(hankel)!=nu or rank_small(hankel,p)!=nu:raise BadPrime('non-generic Hankel projection')
        stats['full_Hankel_rank_checks']+=2
        # exact rational basis and modular basis, same recurrence after reduction for good fixtures
        P0,Q0,D0=extract(H,d,0,p)
        P,Q,D=extract(H,d,M,p)
        expect=lambda T:[[pmod(x,M) for x in r] for r in T]
        if (P,Q,D)!=(expect(P0),expect(Q0),expect(D0)):raise BadPrime('basis mod differs')
        Hlong=moments(A,U,V,m,n+2*d+1)
        for r in D0:
            for k in range(n+1):
                for j in range(m):
                    t=sum(c*Hlong[k+i][l][j] for l,x in enumerate(r) for i,c in enumerate(x))
                    if t:raise BadPrime('projection loses recurrence')
                    stats['exact_recurrence_coefficients']+=1
        J=range(m2,m)
        lifts={}
        for g in gs:
            if any(valuation(fs[j],g,p)>0 for j in J):
                e=min(v for i in range(m) if (v:=valuation(fs[i],g,p))>0)
                lifts[tuple(g)]=lift_factor(D,g,e,p,L)
        for j in J:
            f=[1]
            for g in gs:
                v=valuation(fs[j],g,p)
                if v:f=mul(f,pw(lifts[tuple(g)],v,M),M)
            ff=trim([center(z,M) for z in f])
            assert ff==fs[j]
            recovered[j]=ff;stats['invariant_factor_reconstructions']+=1
        stats['compression_levels']+=1
        if m==1:break
        K=2*d2+1; PX=invert_series(P,K,M,p)
        HH=pmul(PX,Q,M,K)
        H=[[ [center(HH[i][j][k] if len(HH[i][j])>k else 0,M) for j in range(m2)] for i in range(m2)] for k in range(K)]
        assert H==moments(A,U,V,m2,K)
        stats['exact_extended_moment_coefficients']+=K*m2*m2
        m=m2
    assert [recovered[j] for j in range(n)]==fs
    # independently charpoly of the companion blocks is product fs, exact factor recovery suffices.
    stats['complete_matrices']+=1
    stats['singular_matrices']+=int(fs[0][0]==0)
    stats['noncyclic_matrices']+=int(sum(len(f)>1 for f in fs)>1)

def main():
    # No accidental repeated roots of distinct factors modulo selected primes.
    cases=[
      (make([(1,0,0)]),101),(make([(0,0,1)]),103),
      (make([(3,0,0),(2,0,0),(1,0,0)]),101),
      (make([(0,2,0),(0,1,0)]),101), # quadratic splits into two distinct mod-101 roots
      (make([(0,2,0),(0,1,0)]),103), # irreducible quadratic extension mod 103
      (make([(2,1,1),(1,1,1),(1,0,1)]),101),
      (make([(3,0,2),(1,0,1)]),103),
      (make([(0,0,3),(0,0,1),(0,0,1)]),101),
      (make([(2,1,0)]),103), # cyclic, repeated roots 
      (make([(0,1,1),(0,1,1)]),101),
      (make([(1,0,0)]*5),103),
      (make([(0,0,1)]*5),101),
    ]
    extra=[
      ([pw([-1234567,1],3),pw([-1234567,1],2)],101),
      ([pw([1,1,0,1],2),[1,1,0,1]],103),
      ([mul(pw([2,0,1],2),[-3,1]),[2,0,1]],101),
    ]
    for f,p in extra:
        n=sum(len(g)-1 for g in f)
        cases.append((f+[[1]]*(n-len(f)),p))
    fixtures=[(f,p,None) for f,p in cases]
    for n in [2,3,4,5,6]:
        # Dense random integer matrices. Exact Krylov rank with e1 certifies cyclicity.
        while True:
            A=[[rng.randint(-9,9) for _ in range(n)] for _ in range(n)]
            v=[[1] if i==0 else [0] for i in range(n)];K=[]
            for k in range(n):K.append([r[0] for r in v]);v=imat_mul(A,v)
            T=[[F(x) for x in row] for row in K];rank=0
            for j in range(n):
                i=next((i for i in range(rank,n) if T[i][j]),None)
                if i is None:continue
                T[rank],T[i]=T[i],T[rank]
                for i in range(rank+1,n):
                    a=T[i][j]/T[rank][j]
                    T[i]=[x-a*y for x,y in zip(T[i],T[rank])]
                rank+=1
            if rank==n:break
        f=faddeev(A);fixtures.append(([f]+[[1]]*(n-1),107,A))
    for f,p,A in fixtures:
        for attempt in range(40):
            prior=stats.copy()
            try:
                # Discard fixture prime if it merges separate char-zero roots.
                # Here the known squarefree radical degree is computed over Q.
                ff=trim([F(x) for x in f[0]])
                a,b=ff,deriv(ff,1,0)
                while b:a,b=b,rem(a,b,0)
                rad,z=divmodp(ff,scale(a,1/a[-1]),0)
                assert not z
                red=pmod(rad,p)
                if len(red)!=len(rad) or len(gcdp(red,deriv(red,1,p),p))!=1:
                    p=next(x for x in range(p+1,p+100) if all(x%q for q in range(2,int(math.isqrt(x))+1)))
                    raise BadPrime('bad radical prime')
                one(f,p,A);break
            except BadPrime:
                stats.clear();stats.update(prior);stats['rejected_small_projection_or_prime']+=1
        else:raise RuntimeError('too many small fixture failures')
    print(json.dumps(dict(sorted(stats.items())),indent=2))

if __name__=='__main__':main()
