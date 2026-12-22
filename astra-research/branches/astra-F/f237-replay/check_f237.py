#!/usr/bin/env python3
from fractions import Fraction as Q
from random import Random
from itertools import combinations
import json
def I(n):return [[Q(x==y) for y in range(n)] for x in range(n)]
def tr(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def neg(A):return [[-x for x in a] for a in A]
def sub(A,B):return add(A,neg(B))
def cat(A,B):return [a+b for a,b in zip(A,B)]
def rows(A,r):return [A[i] for i in r]
def cols(A,c):return [[a[j] for j in c] for a in A]
def mod(A,p):return [[v.numerator*pow(v.denominator,-1,p)%p for v in a] for a in A]
def rerank(A,p=None):
    B=[list(a) for a in (A if p is None else mod(A,p))]
    l=0;piv=[]
    for j in range(len(B[0])):
        idx=next((i for i in range(l,len(B)) if B[i][j]),None)
        if idx is None:continue
        B[l],B[idx]=B[idx],B[l];b=B[l][j]
        B[l]=[x/b if p is None else x*pow(b,-1,p)%p for x in B[l]]
        for i in range(len(B)):
            if i==l or not B[i][j]:continue
            t=B[i][j];B[i]=[x-t*y if p is None else (x-t*y)%p for x,y in zip(B[i],B[l])]
        l+=1;piv.append(j)
    return B,piv
def rank(A,p=None):return len(rerank(A,p)[1])
def inv(A):
    B,piv=rerank(cat(A,I(len(A))))
    assert piv==list(range(len(A)))
    return [b[len(A):] for b in B]
def unitrows(A,p):
    c=rerank(tr(A),p)[1]
    assert len(c)==len(A[0])
    return c
def kapp(A,B):return sub(mul(A,B),mul(B,A))
def diag(d):return [[Q(v if i==j else 0) for i in range(len(d))] for j,v in enumerate(d)]
def block(Z,n,s):return (rows(cols(Z,list(range(n))),list(range(n))),rows(cols(Z,list(range(n,n+s))),list(range(n))),rows(cols(Z,list(range(n))),list(range(n,n+s))),rows(cols(Z,list(range(n,n+s))),list(range(n,n+s))))
def pack(N,X,Y,D):return cat(N,X)+cat(Y,D)
def im(A,p):return cols(A,rerank(A,p)[1])
def ker(A,p):
    c=rerank(A,p)[1];B=cols(A,c);r=unitrows(B,p);F=mul(inv(rows(B,r)),rows(A,r))
    nc=[i for i in range(len(A[0])) if i not in c]
    Z=[[Q(i==j) for j in nc] for i in range(len(A[0]))]
    for i,j in enumerate(c):Z[j]=[-F[i][l] for l in nc]
    assert all(v==0 for a in mul(A,Z) for v in a)
    return Z
def intersect(A,B,p):
    Z=ker(cat(A,neg(B)),p)
    return mul(A,Z[:len(A[0])])
def lsolve(A,B,p):
    r=unitrows(A,p)
    return mul(inv(rows(A,r)),rows(B,r))
def rsolve(A,B,p):return tr(lsolve(tr(B),tr(A),p))
def deter(A):
    A=[list(a) for a in A];d=Q(1)
    for k in range(len(A)):
        i=next((i for i in range(k,len(A)) if A[i][k]),None)
        if i is None:return Q(0)
        if i!=k:A[i],A[k]=A[k],A[i];d=-d
        t=A[k][k];d*=t;A[k]=[x/t for x in A[k]]
        for i in range(k+1,len(A)):
            u=A[i][k];A[i]=[x-u*y for x,y in zip(A[i],A[k])]
    return d
def one(n,s,m,p,seed):
    r=n+s; rng=Random(seed); tries=0
    while True:
        tries+=1;G=I(r)
        for _ in range(4*r):
            a,b=rng.sample(range(r),2);S=I(r);S[a][b]=Q(rng.choice([-2,-1,1,2]))
            G=mul(G,S)
        GI=inv(G)
        lam=[[rng.randrange(p) for _ in range(r)] for _ in range(m)]
        Z=[mul(mul(GI,diag(v)),G) for v in lam]
        N=[block(z,n,s)[0] for z in Z]
        K={(i,j):kapp(N[i],N[j]) for i,j in combinations(range(m),2)}
        J={ab:im(v,p) for ab,v in K.items()}
        good=True
        for ell in range(2,m):
            qq=[(0,1),(0,ell),(1,ell)]
            good &= all(len(J[v][0])==2*s for v in qq)
            good &= all(rank(cat(J[i],J[j]),p)==3*s for i,j in combinations(qq,2))
        if good:break
    S=[intersect(J[(0,1)],J[(0,2)],p),intersect(J[(0,1)],J[(1,2)],p)]+[intersect(J[(0,i)],J[(1,i)],p) for i in range(2,m)]
    assert all(len(q[0])==s for q in S)
    def split(i,j):
        P=lsolve(cat(S[i],S[j]),K[(i,j)],p)
        return P[:s],P[s:]
    a01,b01=split(0,1);a02,b02=split(0,2);a12,b12=split(1,2)
    X,Y,D=[[None]*m for _ in range(3)]
    X[0]=S[0];Y[1]=neg(a01)
    X[2]=rsolve(mul(S[2],b12),Y[1],p)
    Y[0]=lsolve(X[2],mul(S[2],b02),p);Y[2]=neg(a02)
    X[1]=rsolve(neg(mul(S[1],a12)),Y[2],p)
    DD=lsolve(cat(X[2],neg(X[1])),sub(mul(N[1],X[2]),mul(N[2],X[1])),p)
    D[1],D[2]=DD[:s],DD[s:]
    D[0]=lsolve(X[1],add(sub(mul(N[0],X[1]),mul(N[1],X[0])),mul(X[0],D[1])),p)
    for i in range(3,m):
        u,v=split(0,i);Y[i]=neg(u);X[i]=rsolve(mul(S[i],v),Y[0],p)
        D[i]=lsolve(X[0],sub(mul(X[i],D[0]),sub(mul(N[0],X[i]),mul(N[i],X[0]))),p)
    Zstar=[pack(*b) for b in zip(N,X,Y,D)]
    assert all(not any(v for a in kapp(z,w) for v in a) for z,w in combinations(Zstar,2))
    gam=lsolve(block(Z[0],n,s)[1],X[0],p)
    GG=cat(I(n),[[Q(0)]*s for _ in range(n)])+cat([[Q(0)]*n for _ in range(s)],gam)
    assert all(mul(mul(inv(GG),z),GG)==q for z,q in zip(Z,Zstar))
    # Exact negative at the next digit: a single target slice perturbation.
    k=83;found=None;t=p**k
    for i in range(n):
        for j in range(n):
            B=[list(a) for a in N[1]];B[i][j]+=t
            C=kapp(N[0],B)
            assert mod(C,t)==mod(K[0,1],t)
            for x in combinations(range(n),2*s+1):
                for y in combinations(range(n),2*s+1):
                    q=deter(rows(cols(C,y),x))
                    assert q.denominator==1 and q.numerator%t==0
                    if q.numerator%(t*p):
                        found=dict(coordinate=[i,j],minor_rows=x,minor_cols=y,leading_digit=(q.numerator//t)%p)
                        break
                if found:break
            if found:break
        if found:break
    assert found
    return dict(p=p,n=n,s=s,m=m,seed=seed,construction_trials=tries,exact_extension_coefficients=m*r*r,exact_commutator_coefficients=m*(m-1)//2*r*r,max_coefficient_bits=max(max(abs(v.numerator).bit_length(),v.denominator.bit_length()) for A in Zstar for a in A for v in a),fails_at_bit=k+1,negative=found)
print(json.dumps(dict(status='PASS',fixtures=[one(3,1,4,5,309),one(6,2,5,7,372)]),indent=2))
