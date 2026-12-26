#!/usr/bin/env python3
"""Exact finite-field checks, elementary algorithms deliberately used."""
import json, random
R=random.Random(26061236)
P=3
C={}
def tick(k,n=1): C[k]=C.get(k,0)+n
def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)
def cn(a): return (a%P,) if a%P else ()
Z=()
O=(1,)
X=(0,1)
def deg(a): return len(a)-1
def cf(a,i): return a[i] if 0<=i<len(a) else 0
def add(a,b): return trim((cf(a,i)+cf(b,i))%P for i in range(max(len(a),len(b))))
def neg(a): return trim((-x)%P for x in a)
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    if not a or not b:return Z
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%P
    return trim(c)
def divmodp(a,b):
    assert b
    a=list(a); q=[0]*max(0,len(a)-len(b)+1); v=pow(b[-1],-1,P)
    while len(a)>=len(b):
        j=len(a)-len(b); x=a[-1]*v%P; q[j]=x
        for i,y in enumerate(b):a[i+j]=(a[i+j]-x*y)%P
        while a and not a[-1]:a.pop()
    return trim(q),tuple(a)
def div(a,b):
    q,r=divmodp(a,b);assert not r,(a,b,q,r)
    return q
def monic(a):
    assert a
    return tuple(x*pow(a[-1],-1,P)%P for x in a)
def polyprod(xs):
    a=O
    for x in xs:a=mul(a,x)
    return a
def zeros(m,n):return [[Z for _ in range(n)] for _ in range(m)]
def eye(n):return [[cn(i==j) for j in range(n)] for i in range(n)]
def pmul(A,B,n=None):
    if n is None:n=len(B[0]) if B else 0
    assert all(len(a)==len(B) for a in A)
    D=zeros(len(A),n)
    for i,a in enumerate(A):
        for k,x in enumerate(a):
            if x:
                for j,y in enumerate(B[k]):D[i][j]=add(D[i][j],mul(x,y))
    return D
def pdet(A):
    A=[r[:] for r in A];n=len(A)
    if n==0:return O
    sign=1; last=O
    for i in range(n-1):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return Z
        if j!=i:A[i],A[j]=A[j],A[i];sign=-sign
        a=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                A[j][k]=div(sub(mul(a,A[j][k]),mul(A[j][i],A[i][k])),last)
            A[j][i]=Z
        last=a
    return mul(cn(sign),A[-1][-1])
def pmat(A,I):return [[sub(X if i==j else Z,cn(A[i][j])) for j in I] for i in I]
def rref(A,n):
    A=[a[:] for a in A];pivs=[]
    for j in range(n):
        k=next((i for i in range(len(pivs),len(A)) if A[i][j]%P),None)
        if k is None:continue
        i=len(pivs);A[k],A[i]=A[i],A[k];q=pow(A[i][j]%P,-1,P);A[i]=[x*q%P for x in A[i]]
        for k in range(len(A)):
            if k!=i and A[k][j]:
                q=A[k][j];A[k]=[(x-q*y)%P for x,y in zip(A[k],A[i])]
        pivs.append(j)
    return A,pivs
def rank(A,n=None): return len(rref(A,n if n is not None else (len(A[0]) if A else 0))[1])
def null(A,n):
    B,piv=rref(A,n);out=[]
    for j in range(n):
        if j in piv:continue
        a=[0]*n;a[j]=1
        for i,k in enumerate(piv):a[k]=-B[i][j]%P
        out.append(a)
    return out
def kbase(M,s,b):
    """Enumerate degree filtration, select new shifted-leading independent columns."""
    d=len(s);K=[];Lead=[];e=[]
    if not b:return zeros(d,0),[]
    for h in range(sum(s)+1):
        vs=[(i,j) for i in range(d) for j in range(max(0,h-s[i]+1))]
        T=[[cf(a[i],l-j) for i,j in vs] for a in M for l in range(h+1)]
        for x in null(T,len(vs)):
            a=[[] for _ in range(d)]
            for (i,j),v in zip(vs,x):assert j==len(a[i]);a[i].append(v)
            a=[trim(x) for x in a]
            lv=[cf(a[i],h-s[i]) for i in range(d)]
            if rank(Lead+[lv],d)==len(Lead)+1:
                Lead.append(lv);K.append(a);e.append(h)
                if len(K)==b:
                    K=[list(x) for x in zip(*K)]
                    assert all(not x for row in pmul(M,K,b) for x in row)
                    assert sum(e)<=sum(s)
                    tick("kernel_basis_columns",b);tick("kernel_exact_zero_entries",len(M)*b)
                    tick("degree_bounds",sum(e)+b)
                    return K,e
    raise AssertionError(("kernel degree",d,s,b,e))
def mat(A,B,n=None):
    if n is None:n=len(B[0]) if B else 0
    return [[sum(x*B[k][j] for k,x in enumerate(a))%P for j in range(n)] for a in A]
def tr(A,n=None): return [list(x) for x in zip(*A)] if A else [[] for _ in range(n or 0)]
def vec(A,v):return [sum(x*y for x,y in zip(a,v))%P for a in A]
def rnd(m,n):return [[R.randrange(P) for _ in range(n)] for _ in range(m)]
def submat(A,I,J):return [[A[i][j] for j in J] for i in I]
def poly(A):return [[cn(x) for x in a] for a in A]
def paste(A,B,i,j,sgn=1):
    for k,row in enumerate(B):
        for l,x in enumerate(row):A[i+k][j+l]=add(A[i+k][j+l],mul(cn(sgn),x))
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
