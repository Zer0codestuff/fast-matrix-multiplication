#!/usr/bin/env python3
"""Independent numeric stress test for F809/F810 (not the analytic proof)."""
from itertools import product
from random import Random

def det(M):
    n=len(M)
    if n==0: return 1
    if n==1: return M[0][0]
    A=[list(row) for row in M]; sign=last=1
    for i in range(n-1):
        a=next((j for j in range(i,n) if A[j][i]),None)
        if a is None:return 0
        if a!=i: A[a],A[i]=A[i],A[a]; sign=-sign
        piv=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                num=A[j][k]*piv-A[j][i]*A[i][k]
                assert num%last==0
                A[j][k]=num//last
        last=piv
    return sign*A[-1][-1]

def adj(M):
    return [[(-1)**(i+j)*det([[M[u][v] for v in range(len(M)) if v!=i]
                    for u in range(len(M)) if u!=j]) for j in range(len(M))] for i in range(len(M))]

def rank(M, p):
    A=[list(row) for row in M]; r=0
    for j in range(len(A[0])):
        s=next((s for s in range(r,len(A)) if A[s][j]%p),None)
        if s is None:continue
        A[s],A[r]=A[r],A[s]; iv=pow(A[r][j],-1,p)
        for s in range(r+1,len(A)):
            u=A[s][j]*iv%p
            for k in range(j+1,len(A[0])):
                A[s][k]=(A[s][k]-u*A[r][k])%p
        r+=1
        if r==len(A):return r
    return r

def tr(M):return list(zip(*M))
def mat(M,N):
    C=tr(N)
    return [[sum(a*b for a,b in zip(row,col)) for col in C] for row in M]
def kr(alpha,k):
    return [[alpha[i//k][j//k]*int(i%k==j%k) for j in range(2*k)] for i in range(2*k)]
def get(N,h,k):
    # Index a single row of K through the explicit F808 entry table.
    out=[[0]*(3*k) for _ in range(3*k)]
    for i in range(k):
        for j in range(k):
            a,c,b,d=N[i][j],N[i][j+k],N[i+k][j],N[i+k][j+k]
            l=((-b,-d,0),(c,0,a),(a+d,c,b))
            for u,v in product(range(3),repeat=2):out[k*u+i][k*v+j]=l[u][v]
    return out

rng=Random(809810)
m=0
for _ in range(800):
    N=[[rng.randrange(-5,6) for _ in range(4)] for _ in range(4)]
    if _%3==1:
        N[2]=[x+y for x,y in zip(N[0],N[3])]
    if _%3==2:
        N[2]=[x+y for x,y in zip(N[0],N[1])]
        N[3]=[x-y for x,y in zip(N[0],N[1])]
    z=adj(N)
    for alph in range(4):
        a=[[rng.randrange(-2,3) for _ in range(2)] for _ in range(2)]
        if alph==1:a[1]=a[0][:]
        K=get(mat(kr(tr(a),2),N),0,2)
        H=mat(z,kr(tr(adj(a)),2))
        d=det([[H[i][j]+H[i+2][j+2] for j in range(2)] for i in range(2)])
        assert det(K)==det(a)**2*d, (N,a,K,H)
        m+=1
print(m,'integer identities checked')
for p in (2,3,101):
    hist={}
    for _ in range(360):
        N=[[rng.randrange(p) for _ in range(4)] for _ in range(4)]
        if _%3==1:
            N[2]=[(a+b)%p for a,b in zip(N[0],N[3])]
        if _%3==2:
            N[2]=[(a+b)%p for a,b in zip(N[0],N[1])]
            N[3]=[(a-b)%p for a,b in zip(N[0],N[1])]
        r=rank(N,p); z=adj(N)
        # Ascertain geometric max using an exhaustive 0,1 set for the Q determinant, a
        # homogeneous quadratic (its squares are independent after Boolean reduction).
        q=max(rank([[H[i][j]+H[i+2][j+2] for j in range(2)] for i in range(2)],p)
              for aa in product((0,1),repeat=4)
              for H in [mat(z,kr(tr(adj([aa[:2],aa[2:]])),2))])
        assert (r==4 and q==2) or (r==3) or (r<=2 and q==0)
        # Base-field trigger confirmed when an invertible center realizing it exists;
        # absence at small primes is not an algebraic-closure counterexample.
        av=(product(range(p),repeat=4) if p<=3
            else (tuple(rng.randrange(p) for _ in range(4)) for i in range(60)))
        kmax=max(rank(get(mat(kr(tr([a[:2],a[2:]]),2),N),0,2),p)
                 for a in av if (a[0]*a[3]-a[1]*a[2])%p)
        if p>=3: assert (kmax>=5)==(r>=3),(p,N,r,kmax,q)
        else: assert kmax<=4 or r>=3
        hist[r,q,kmax]=1+hist.get((r,q,kmax),0)
    print(p, sorted(hist.items()))
