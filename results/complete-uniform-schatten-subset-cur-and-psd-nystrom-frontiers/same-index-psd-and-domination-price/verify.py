from fractions import Fraction as F
import random,json
from math import comb
counts={}
def check(k,x):
    assert x,k
    counts[k]=counts.get(k,0)+1
def shape(A): return len(A),len(A[0])
def tr(A): return [list(z) for z in zip(*A)]
def mm(A,B):
    assert len(A[0])==len(B)
    return [[sum(x*y for x,y in zip(row,col)) for col in tr(B)] for row in A]
def add(A,B):return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(u,v)] for u,v in zip(A,B)]
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[F(v[i]) if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def take(A,R,C):return [[A[i][j] for j in C] for i in R]
def inv(A):
    n=len(A);B=[list(map(F,row))+eye for row,eye in zip(A,I(n))]
    for j in range(n):
        k=next(k for k in range(j,n) if B[k][j])
        B[j],B[k]=B[k],B[j];u=B[j][j];B[j]=[x/u for x in B[j]]
        for k in range(n):
            if k!=j:
                u=B[k][j];B[k]=[x-u*y for x,y in zip(B[k],B[j])]
    return [row[n:] for row in B]
def rank(A):
    B=[list(map(F,row)) for row in A];p=0
    for j in range(len(B[0])):
        k=next((k for k in range(p,len(B)) if B[k][j]),None)
        if k is None:continue
        B[p],B[k]=B[k],B[p];u=B[p][j]
        B[p]=[x/u for x in B[p]]
        for k in range(p+1,len(B)):
            u=B[k][j];B[k]=[x-u*y for x,y in zip(B[k],B[p])]
        p+=1
        if p==len(B):break
    return p
def scal(a,A):return [[a*v for v in x] for x in A]
def col(A,L):return take(A,range(len(A)),L)
def lift(J,idx,n):
    out=[[F(0)]*len(J[0]) for _ in range(n)]
    for i,row in zip(idx,J):out[i]=row[:]
    return out
def gram(A):return mm(tr(A),A)
def rot(n,i,j,t):
    A=I(n);x=(1-t*t)/(1+t*t);y=2*t/(1+t*t)
    A[i][i]=A[j][j]=x;A[i][j]=y;A[j][i]=-y
    return A
def ort(n,rng):
    A=I(n)
    for k in range(n+2):
        i,j=rng.sample(range(n),2)
        A=mm(A,rot(n,i,j,F(rng.randrange(1,7),9)))
    return A
def determinant(A):
    B=[list(map(F,row)) for row in A];res=F(1)
    for j in range(len(B)):
        k=next((k for k in range(j,len(B)) if B[k][j]),None)
        if k is None:return F(0)
        if k!=j:B[j],B[k]=B[k],B[j];res=-res
        x=B[j][j];res*=x
        for k in range(j+1,len(B)):
            a=B[k][j]/x;B[k]=[u-a*v for u,v in zip(B[k],B[j])]
    return res
def eprofile(A):
    import itertools
    n=len(A)
    return [sum(determinant(take(A,S,S)) for S in itertools.combinations(range(n),j)) for j in range(1,n+1)]
def powm(A,h):
    assert h>=0
    S=I(len(A))
    while h:
        if h&1:S=mm(S,A)
        A=mm(A,A);h//=2
    return S
def trace(A):return sum(A[i][i] for i in range(len(A)))
def pos(A):
    # exact symmetric inertia by congruence, including singular zero diagonal pivots
    B=[list(map(F,row)) for row in A];p=0
    while B:
        n=len(B);k=next((i for i in range(n) if B[i][i]),None)
        if k is None:
            ij=next(((i,j) for i in range(n) for j in range(i+1,n) if B[i][j]),None)
            if ij is None:return p
            i,j=ij;S=I(n);S[j][i]=F(1)
            B=mm(mm(tr(S),B),S);k=i;assert B[k][k]
        q=B[k][k];p+=q>0;idx=[i for i in range(n) if i!=k]
        B=[[B[i][j]-B[i][k]*B[k][j]/q for j in idx] for i in idx]
    return p
def sht(A,t):return sub(A,scal(t,I(len(A))))
def cnt(A,t):return pos(sht(A,t))
rng=random.Random(1907);noncommute=0
for case in range(50):
    a=1+case%3;b=2+(case//3)%3;n=a+b
    F0=[[F(rng.randint(-6,6),rng.randint(2,7)) for j in range(b)] for i in range(b)]
    C=add(gram(F0),scal(F(1,9),I(b)))
    B=[[F(rng.randint(-8,8),rng.randint(2,5)) for j in range(a)] for i in range(b)]
    G=mm(B,tr(B));C2=mm(C,C)
    E=[[F(0)]*a+row for row in tr(B)]+[row+tail for row,tail in zip(B,C)]
    if mm(C2,G)!=mm(G,C2):noncommute+=1
    for t in (F(1,16),F(1,2),F(1),F(3,2),F(4),F(12),F(32)):
        S=sht(add(C,scal(1/t,G)),t)
        check('exact_schur_positive_inertia',cnt(E,t)==pos(S))
        T=sht(add(C2,scal(2,G)),t*t)
        check('positive_eigenvalue_count_upper',cnt(E,t)<=pos(T))
        M=sub(sub(scal(t*t,I(b)),scal(t,C)),G)
        rhs=scal(F(1,2),sub(sub(scal(t*t,I(b)),C2),scal(2,G)))
        check('literal_loewner_square',sub(M,rhs)==scal(F(1,2),powm(sht(C,t),2)))
    for z in range(1,7):
        S=trace(powm(C2,z));D=trace(powm(add(C2,G),z));H=trace(powm(add(C2,scal(2,G)),z));p=2*z
        check('noncommuting_trace_gain_doubling',H-S<=2**z*(D-S))
        check('literal_even_residual_excess',trace(powm(E,p))<=S+(1+2**(p-1))*max(2,2**z)*(D-S))
        for t in (F(1,8),F(1,2),F(1),F(3)):
            K=sub(powm(add(scal(t,C2),G),z-1),powm(scal(t,C2),z-1))
            check('trace_gain_derivative_nonnegative',trace(mm(C2,K))>=0)
check('noncommuting_banks',noncommute>45)
# Exact scalar block cases with rational positive/negative eigenvalues via square products.
for a in (F(1),F(3,2),F(4),F(16),F(4,3)):
    for b in (F(1,8),F(1,2),F(1),F(2,3)):
        l,n=a*a,b*b;c=l-n;h=a*b
        if c<0:continue
        E=[[F(0),h],[h,c]]
        check('literal_scalar_positive_negative_spectrum',trace(E)==l-n and determinant(E)==-l*n)
        D=c*c+h*h
        for p in (1,2,3,4,5,8,12,16):
            check('scalar_negative_part_charge',n**p<=2**(p-1)*(l**p-c**p))
            # For odd p, square nonnegative sides to check positive-part bound.
            check('scalar_positive_part_bound',l**(2*p)<=(c*c+2*h*h)**p)
            if p%2==0:
                z=p//2
                check('scalar_excess_comparison',l**p+n**p<=c**p+(1+2**(p-1))*max(2,2**z)*(D**z-c**p))
# Actual rational selected span and PSD compression vs known full optimal rank-r spectrum.
for case in range(36):
    n=4+case%3;r=1+case%(n-1)
    lam=[F(2*n-j,3+(j%2)) for j in range(n)]
    lam=sorted(lam,reverse=True)
    Q=ort(n,rng);A=mm(mm(Q,diag(lam)),tr(Q));Iset=list(range(r))
    Cb=col(A,Iset);P=mm(mm(Cb,inv(gram(Cb))),tr(Cb))
    X=mm(mm(P,A),P)
    M=mm(mm(inv(gram(Cb)),mm(mm(tr(Cb),A),Cb)),inv(gram(Cb)))
    check('actual_same_index_psd_representation',X==mm(mm(Cb,M),tr(Cb)) and rank(X)==r and pos(X)==r)
    check('exact_projector',mm(P,P)==P and P==tr(P))
    C=mm(mm(sub(I(n),P),A),sub(I(n),P));L=mm(sub(I(n),P),A);D=mm(L,tr(L))
    E=sub(A,X)
    for z in (1,2,3,4,6):
        p=2*z;S=sum(x**p for x in lam[r:]);T=trace(powm(D,z));R=trace(powm(E,p))
        check('compressive_tail_interlacing_trace',trace(powm(C,p))>=S)
        check('actual_selected_span_relative_excess',R<=S+(1+2**(p-1))*max(2,2**z)*(T-S))
print(json.dumps(counts,sort_keys=True,indent=2))
