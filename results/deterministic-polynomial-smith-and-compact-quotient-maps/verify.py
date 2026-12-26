#!/usr/bin/env python3
"""Deterministic exact top-r tree / Hermite removal checks.
Elementary reference Smith and kernel computations in fixtures; no performance assertion."""
import core as c
from reference import *
def maxdeg(A):return max((deg(x)for row in A for x in row),default=-1)
def lcm(a,b):return monic(div(mul(a,b),gcd(a,b)))
def xr(k):return (0,)*k+O
def col(A,j):return [a[j]for a in A]
def iszero(A):return all(not x for row in A for x in row)
def modular_smith(P,s):
    if not P or not P[0]:return [],zeros(len(P),0),[],[]
    orig,L,W=smith(P);C=pmul(P,W)
    ds=[];cols=[];rows=[]
    for i,a in enumerate(orig):
        d,u=unit_normalizer(a,s);ds.append(d)
        cc=[rem(mul(x,u),s)for x in col(C,i)]
        assert gcd(u,s)==O
        rr=[rem(x,s)for x in L[i]]
        cols.append(cc);rows.append(rr)
        tick("modular_smith_normalizations")
    H=tr(cols)
    # Subdiagonal check on every principal left witness.
    T=redmat(pmul(rows,H),s)
    assert T==redmat(diag(ds),s)
    ss=[div(s,d)for d in ds]
    assert all(not rem(a,b)for a,b in zip(ds[1:],ds[:-1]))
    return ss,H,rows,ds
def redmat(A,s):return [[rem(x,s)for x in row]for row in A]
def kernel(A):
    fs,L,V=smith(A);rank=sum(bool(x)for x in fs)
    assert rank==len(A)
    K=[a[rank:]for a in V]
    assert iszero(pmul(A,K))
    # A primitive basis sits in a square unimodular V.
    assert deg(pdet(V))==0
    tick("primitive_kernel_slots",len(K)*(len(K[0])if K else 0))
    return K
def hcat(A,B):return [a+b for a,b in zip(A,B)]
def tree(F):
    n=len(F)
    if n==1:return (F,monic(F[0][0]),None)
    r=n//2
    K1=kernel(F[r:]);K2=kernel(F[:r])
    A=pmul(F,K1);B=pmul(F,K2)
    assert iszero(A[r:])and iszero(B[:r])
    t1=tree(A[:r]);t2=tree(B[r:])
    s=lcm(t1[1],t2[1])
    # The full child sum is usually NOT a direct sum; compare exact type and determinant.
    f,_,_=smith(F);assert s==f[-1]
    if deg(pdet(A[:r]))+deg(pdet(B[r:]))>deg(pdet(F)):tick("genuine_overlapping_children")
    tick("tree_nodes")
    return F,s,(K1,K2,t1,t2)
def bucket_multiply(K,P,s,N=None):
    n=len(K);p=len(K[0]);q=len(P[0])if P else 0
    K=redmat(K,s)
    lengths=[max(1,max(deg(x)+1 for x in col(K,i)))for i in range(p)]
    N=max(n,sum(lengths),q*deg(s),N or 0)
    delta=(N+n-1)//n
    buckets={}
    for i,d in enumerate(lengths):
        h=delta
        while h<d:h*=2
        buckets.setdefault(h,[]).append(i)
    val=zeros(n,q)
    for h,I in buckets.items():
        C=[[row[i]for i in I]for row in K]
        jobs=[(j,l)for j in range(q)for l in range(0,deg(s),h)]
        D=[[trim(P[i][j][l:l+h])for j,l in jobs]for i in I]
        B=pmul(C,D)
        for i,row in enumerate(B):
            for x,(j,l) in zip(row,jobs):val[i][j]=add(val[i][j],mul(x,xr(l)))
        assert len(I)<=2*((N+h-1)//h)
        if h>delta:assert len(jobs)<=3*((N+h-1)//h)
        tick("bucket_products");tick("bucket_literal_coefficient_slots",n*len(jobs)*h)
    val=redmat(val,s)
    assert val==redmat(pmul(K,P),s)
    return val
def select(T,s,r):
    F,local,children=T;n=len(F)
    assert not rem(s,local)
    if children is None:
        P=[[div(s,local)if local!=O else Z]]
        factors=[local]
    else:
        K1,K2,t1,t2=children
        S1,M1=select(t1,s,r);S2,M2=select(t2,s,r)
        C=hcat(bucket_multiply(K1,M1,s),bucket_multiply(K2,M2,s))
        assert iszero(redmat(pmul(F,C),s))
        ss,N,left,ds=modular_smith(C,s)
        h=min(r,n)
        factors=list(reversed(ss[:h]));P=[list(reversed(a[:h]))for a in N]
        tick("actual_overlapping_generator_merges")
    full,_,_=smith(F)
    assert factors==full[-min(r,n):]
    assert iszero(redmat(pmul(F,P),s))
    aa,_,_,_=modular_smith(P,s)
    assert list(reversed(aa))==factors
    tick("top_r_literal_membership_entries",n*len(factors));tick("top_r_exact_factors",len(factors))
    return factors,P
def row_linearize(F):
    n=len(F);e=[max(map(deg,a))for a in F];N=n+sum(e);d=(N+n-1)//n
    k=[max(0,h//d)for h in e]
    m=n+sum(k);G=zeros(m,m);W=zeros(m,n);paste(W,eye(n),0,0);base=n
    for i in range(n):
        for j in range(n):G[i][j]=trim(F[i][j][:d])
        if k[i]:
            G[i][base]=xr(d)
            for h in range(1,k[i]+1):
                row=base+h-1
                for j in range(n):G[row][j]=trim(F[i][j][h*d:(h+1)*d])
                G[row][row]=neg(O)
                if h<k[i]:G[row][row+1]=xr(d)
                # reconstruct from original variables, exact Schur complement witness
                for j in range(n):W[row][j]=trim(F[i][j][h*d:])
            base+=k[i]
    assert maxdeg(G)<=d and m<=2*n
    assert pmul(G,W)==F+zeros(m-n,n)
    assert monic(pdet(G))==monic(pdet(F))
    tick("row_link_literal_entries",m*n);tick("row_auxiliary_units",m-n)
    return G,n,W
def row_hnf(A):
    A=[a[:]for a in A];orig=[a[:]for a in A];n=len(A);U=eye(n)
    for k in range(n):
        i=next(i for i in range(k,n)if A[i][k])
        A[k],A[i]=A[i],A[k];U[k],U[i]=U[i],U[k]
        while True:
            i=next((i for i in range(k+1,n)if A[i][k]),None)
            if i is None:break
            q,r=divmodp(A[i][k],A[k][k]);rowadd(A,i,k,neg(q));rowadd(U,i,k,neg(q))
            if r:A[i],A[k]=A[k],A[i];U[i],U[k]=U[k],U[i]
        h=cn(pow(A[k][k][-1],-1,c.P));scale_row(A,k,h);scale_row(U,k,h)
        for i in range(k):
            q,r=divmodp(A[i][k],A[k][k]);rowadd(A,i,k,neg(q));rowadd(U,i,k,neg(q))
    assert pmul(U,orig)==A and deg(pdet(U))==0
    assert all(A[i][i] and A[i][i][-1]==1 and all(not x for x in A[i][:i])for i in range(n))
    assert all(deg(A[i][j])<deg(A[j][j])for i in range(n)for j in range(i+1,n))
    tick("literal_square_hermite_entries",n*n)
    return A
def get_top(F,r):
    G,n,W=row_linearize(F);T=tree(G);s=T[1]
    S,P=select(T,s,r);P=P[:n]
    # Check projection into original fractional-coordinate lattice retains all selected factors.
    assert iszero(redmat(pmul(F,P),s))
    a,_,_,_=modular_smith(P,s);assert list(reversed(a))==S
    tick("projected_fraction_entries",n*len(S))
    return s,S,P
def full_smith(F):
    n=len(F);ref,_,_=smith(F)
    F=tr(row_hnf(tr(F)));taken=[];j=0;N=n+deg(pdet(F))
    while j<n:
        T=tree(row_linearize(F)[0]);s=T[1]
        if s==O:
            taken=[O]*(n-j)+taken;break
        r=min(j+1,n-j);assert r*deg(s)<=N
        S,P=select(T,s,r);P=P[:n]
        a,_,_,_=modular_smith(P,s);assert list(reversed(a))==S
        Y=[[div(x,s)for x in row]for row in pmul(F,P)]
        assert all(max(map(deg,b))<max(map(deg,a))for a,b in zip(F,Y))
        # Actual square HNF enlargement, not an already-known Smith list.
        A=hcat(tr(F),zeros(n,r))+hcat(tr(Y),eye(r))
        H=row_hnf(A);E=tr([row[:n]for row in H[:n]])
        assert sum(max(map(deg,row))for row in E)==deg(pdet(E))
        assert deg(pdet(F))-deg(pdet(E))==sum(map(deg,S))
        taken=S+taken;j+=r
        ef,_,_=smith(E);assert ef==[O]*j+ref[:n-j]
        tick("removed_factor_orders",len(S));tick("dyadic_hermite_module_enlargements")
        F=E
    assert taken==ref
    tick("deterministic_full_smith_instances")
    return taken
def make_case(n,rep):
    fs=[];f=O
    for i in range(n):
        if (rep+i)%4!=0:
            f=mul(f,(R.randrange(c.P),1))
        fs.append(f)
    if rep%5==0:fs=[O]*(n-1)+[polyprod([(R.randrange(c.P),1)]*(n+2))]
    if rep%7==0:fs=[(0,0,1)]*n
    A=diag(fs)
    for j in range(2*n):
        if n<2:break
        i,k=R.sample(range(n),2);p=trim(R.randrange(c.P)for _ in range(1+rep%3))
        if j%2==0:rowadd(A,i,k,p)
        else:coladd(A,i,k,p)
    return A
def main():
    for prime in [2,3,5]:
        c.P=prime
        for rep in range(12):
            n=2+rep%3;F=make_case(n,rep)
            full_smith(F)
            for r in [1,min(2,n),n]:
                s,S,P=get_top(F,r)
                ref,_,_=smith(F);assert S==ref[-r:]
        # Random arbitrary nonsingular polynomial matrices outside known diagonal construction.
        for rep in range(8):
            n=2+rep%2
            F=[[trim(R.randrange(c.P)for _ in range(2+rep%3))for j in range(n)]for i in range(n)]
            if pdet(F):full_smith(F)
        # Highly skewed products deliberately outside degree-balanced leaf tests.
        for rep in range(10):
            n=5+rep%3;p=n//2+1;q=1+rep%3;s=polyprod([(R.randrange(c.P),1)for _ in range(11+rep)])
            K=[[trim(R.randrange(c.P)for _ in range(1+((2*i+j+rep)%4)*5))for j in range(p)]for i in range(n)]
            P=[[trim(R.randrange(c.P)for _ in range(deg(s)))for _ in range(q)]for _ in range(p)]
            bucket_multiply(K,P,s)
    print(json.dumps({"checks":c.C,"exact":True},sort_keys=True,indent=2))
if __name__=="__main__":main()
