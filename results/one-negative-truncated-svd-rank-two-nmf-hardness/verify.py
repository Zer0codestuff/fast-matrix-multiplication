#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools as it
import json
from collections import Counter

count=Counter()
def ck(v,label):
    assert v,label
    count[label]+=1
def tr(A):return [list(x) for x in zip(*A)]
def add(A,B):return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(u,v)] for u,v in zip(A,B)]
def scl(A,c):return [[c*x for x in r] for r in A]
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def mm(A,B):
    Bt=tr(B)
    return [[sum(a*b for a,b in zip(u,v)) for v in Bt] for u in A]
def dot(A,B):return sum(a*b for u,v in zip(A,B) for a,b in zip(u,v))
def f2(A):return dot(A,A)
def outer(a,b):return [[x*y for y in b] for x in a]
def trace(A):return sum(A[i][i] for i in range(len(A)))
def neg(A):return [[max(0,-v) for v in row] for row in A]

def data(s,edges):
    M=8*(s+1); d=100000*(s+1)**3; a=d-2
    P=10*(d+M+s+2)**2; H=1000000*P**6
    m=s+2;t=s+3
    G=[[int(tuple(sorted((i,j))) in edges and i!=j) for j in range(s)] for i in range(s)]
    C=[[Q(0) for j in range(m)] for i in range(m)]
    for i,j in it.product(range(s),repeat=2): C[i][j]=Q(d*(i==j)+G[i][j])-Q(s,s+1)
    C[s][s]=a;C[s+1][s+1]=a;C[s][s+1]=-M
    u0=[Q(1)]*(s+1)+[Q(2*d)]
    v0=[Q(1)]*(s+1)+[Q(M+1)]
    u=u0+[Q(H)];v=v0+[Q(H)]
    A0=[r+[Q(0)] for r in C]+[[Q(0)]*t]
    X=add(outer(u,v),A0)
    return M,d,a,P,H,C,u0,v0,u,v,A0,X
def clique_num(s,edges):
    return max(len(S) for k in range(s+1) for S in it.combinations(range(s),k) if all((i,j) in edges for i,j in it.combinations(S,2)))

for s in range(2,9):
    for J in range(1,s+1):
        edges=set(it.combinations(range(J),2))
        M,d,a,P,H,C,u0,v0,u,v,A0,X=data(s,edges)
        t=s+3
        lam=Q(d-1)+Q(J,s+1)
        z=[Q(int(i<J)) for i in range(t)]
        Y=add(outer(u,v),scl(outer(z,z),lam/J))
        T=f2(C)-lam*lam
        ck(f2(sub(X,Y))==T,"literal_nonnegative_two_term_clique_witness")
        ck(all(x>0 and (x*(s+1)).denominator==1 for r in X for x in r),"strict_positive_integer_matrix")
        mu0=d-1+Q(J-1,s+1)
        ck(lam*lam-mu0*mu0>200*(s+1)**2+1,"explicit_clique_gap")
        ck(2*s*s+2*M*(M+1)+1<200*(s+1)**2,"signed_debit_guard")
        ck(f2(C)<=Q(P,3)**2 and sum(x*x for x in u0)<=Q(P,3)**2 and sum(x*x for x in v0)<=Q(P,3)**2,"conservative_budget")
        ck(a+Q(M,2)>d+s and a+M<2*d and M+1-Q(a,2)<-1 and 2*d-(a+M)>1,"decoy_exact_margin")
        eta=Q(2*P*P,H)
        ck(50*P*eta<Q(1,4) and Q(8*P**3,H)<Q(1,100*P),"exact_perturbation_guards")
        # Actual asymmetric signed rank-one trial; compare known maximum
        # on this literal graph plus decoy. All trial corrections fit K.
        K0=outer(u0,v0)
        for seed in range(6):
            xx=[Q((i+seed)%5-2,3) for i in range(t-1)]
            yy=[Q((2*i+seed)%7-3,4) for i in range(t-1)]
            S=outer(xx,yy)
            ck(all(x>=-k for r,b in zip(S,K0) for x,k in zip(r,b)),"signed_rank_one_feasible")
            ck(f2(sub(C,S))>=f2(C)-lam*lam-2*dot(neg(C),K0),"literal_asymmetric_rank_one_bound")
        # Vary actual two columns with a tiny physical anchor perturbation.
        ep=[Q((i%3)-1,4*H) for i in range(t-1)]+[Q(1,4*H)]
        eq=[Q((i%5)-2,8*H) for i in range(t-1)]+[-Q(1,8*H)]
        Up=[x+y for x,y in zip(u,ep)]; Vp=[x+y for x,y in zip(v,eq)]
        # Tiny changes in full factor outer product; true Schur is the original upper pure rank-one correction.
        Yp=add(outer(Up,Vp),scl(outer(z,z),lam/J))
        b=Yp[-1][-1]; p=[r[-1] for r in Yp[:-1]]; q=Yp[-1][:-1]
        K=scl(outer(p,q),1/b)
        S=sub([r[:-1] for r in Yp[:-1]],K)
        R=sub(K0,K)
        ck(S==scl(outer(z[:-1],z[:-1]),lam/J),"actual_physical_schur")
        ck(all(x>=-k for r,bk in zip(S,K) for x,k in zip(r,bk)),"literal_schur_nonnegative_bound")
        ck(f2(R)<Q(8*P**3,H)**2,"literal_anchor_residual_guard")
        ck(dot(neg(C),K)<=s*s+M*(M+1)+Q(1,100),"literal_negative_part_debit")
        ck(f2(sub(X,Yp))>=f2(C)-lam*lam-200*(s+1)**2,"literal_final_cost_debit")
        # The actual rational projector comparison.
        Lu=scl(outer(u,u),1/sum(x*x for x in u));Rv=scl(outer(v,v),1/sum(x*x for x in v))
        Cp=mm(mm(sub(eye(t),Lu),A0),sub(eye(t),Rv))
        ck(mm([u],Cp)==[[0]*t] and mm(Cp,[[x] for x in v])==[[0] for _ in range(t)],"actual_orthogonal_residual")
        ck(f2(sub(A0,Cp))<=eta*eta,"literal_projector_guard")

# Exact interval arithmetic on characteristic polynomials, *actual* truncated
# SVD of the huge positive integer matrices, not merely a reference sign pattern.
def iv(v):return (Q(v),Q(v))
def ia(a,b):return (a[0]+b[0],a[1]+b[1])
def im(a,b):
    v=[x*y for x in a for y in b];return (min(v),max(v))
def idiv(a,b):
    assert b[0]*b[1]>0
    return im(a,(1/b[1],1/b[0]))
def ihorner(co,x):
    z=iv(0)
    for c in co:z=ia(im(z,x),iv(c))
    return z
def horner(co,x):
    z=Q(0)
    for c in co:z=z*x+c
    return z

def inertia(A):
    A=[list(map(Q,r)) for r in A]; pos=negc=zero=0
    while A:
        n=len(A)
        k=next((i for i in range(n) if A[i][i]),None)
        if k is None:
            v=next(((i,j) for i in range(n) for j in range(i+1,n) if A[i][j]),None)
            if v is None:zero+=n;break
            i,j=v;order=[i,j]+[h for h in range(n) if h not in v]
            A=[[A[i][j] for j in order] for i in order]
            b=A[0][1];pos+=1;negc+=1
            A=[[A[i][j]-(A[i][0]*A[1][j]+A[i][1]*A[0][j])/b for j in range(2,n)] for i in range(2,n)]
        else:
            order=[k]+[i for i in range(n) if i!=k]
            A=[[A[i][j] for j in order] for i in order]
            v=A[0][0]
            pos+=v>0;negc+=v<0
            A=[[A[i][j]-A[i][0]*A[0][j]/v for j in range(1,n)] for i in range(1,n)]
    return pos,negc,zero

def charadj(G,X):
    n=len(G); B=eye(n); c=[Q(1)]; poly=[mm(X,B)]
    for k in range(1,n+1):
        GB=mm(G,B)
        ci=-trace(GB)/k;c.append(ci)
        B=add(GB,scl(eye(n),ci))
        if k<n:poly.append(mm(X,B))
    ck(B==[[0]*n for _ in range(n)],"actual_cayley_hamilton")
    return c,poly

def refine_root(co,lo,hi,steps):
    sl=horner(co,lo);sh=horner(co,hi)
    assert sl*sh<0
    for _ in range(steps):
        mid=(lo+hi)/2
        sm=horner(co,mid)
        if not sm:
            # In actual fixtures all selected roots are irrational. If an exact
            # rational root occurs, return a punctually isolated interval.
            return mid,mid
        if sl*sm<0:hi=mid;sh=sm
        else:lo=mid;sl=sm
    return lo,hi

for s,seed in ((2,0),(2,1),(3,0),(3,1),(4,1)):
    edges={(i,j) for i,j in it.combinations(range(s),2) if (i+j+seed)%2==0}
    M,d,a,P,H,C,u0,v0,u,v,A0,X=data(s,edges)
    n=len(X); sc=s+1; X=scl(X,sc); G=mm(tr(X),X)
    # Literal sign-inertia counts guarantee both brackets contain exactly the
    # desired eigenvalue, even at this enormous anchor dynamic range.
    int1=(Q(sc*sc*H**4,2),Q(2*sc*sc*(H*H+P*P+1)**2))
    int2=(Q(sc*sc)*(Q(a)+Q(M,2)-1)**2,Q(sc*sc)*(a+M+1)**2)
    for bounds,want in ((int1,(1,0)),(int2,(2,1))):
        for t,k in zip(bounds,want):
            p,_,z=inertia(sub(G,scl(eye(n),t)))
            ck(p==k and z==0,"actual_exact_eigenvalue_isolation")
    co,poly=charadj(G,X); der=[co[i]*(n-i) for i in range(n)]
    # Coefficient order n-1,...,0. P_lambda=adj(lambda I-G)/chi'(lambda).
    num=[[[P[i][j] for P in poly] for j in range(n)] for i in range(n)]
    roots=[int1,int2]
    # Rational bisection and outward interval evaluation, until all actual
    # entries of X(P_1+P_2) are certified, with nonzero constant sign margins.
    good=False
    for roundno in range(160):
        roots=[refine_root(co,*r,64) if r[0]!=r[1] else r for r in roots]
        dens=[ihorner(der,r) for r in roots]
        if any(a*b<=0 for a,b in dens):continue
        signs=[]
        for i,j in it.product(range(n),repeat=2):
            f=iv(0)
            for root,den in zip(roots,dens):f=ia(f,idiv(ihorner(num[i][j],root),den))
            signs.append(f[1]<-1 if (i,j)==(s,s+1) else f[0]>1)
        if all(signs):
            good=True
            for b in signs:ck(b,"actual_certified_truncated_svd_entry_sign")
            break
    ck(good,"actual_exact_unique_svd_sign_instance")
print(json.dumps({"exact_counts":dict(sorted(count.items())),"total":sum(count.values())},sort_keys=True,indent=2))
