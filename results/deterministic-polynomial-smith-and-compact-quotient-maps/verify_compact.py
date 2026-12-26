#!/usr/bin/env python3
"""Exact deterministic block massager and balanced reciprocal module gauge."""
import core as c
import reference as old
from verify import *
def detcompact(Q):
    n=len(Q);f,_,_=smith(Q);M=zeros(n,0);U=[];T=[];S=[]
    B=eye(2*n)
    for i in range(n):
        for j in range(n):B[i][j]=Q[i][j]
    used=0;N=n+sum(max(0,maxdeg([row]))for row in Q)
    while used<n:
        root=tree(row_linearize(B)[0]);s=root[1]
        r=min(used+1,n-used)
        if s==O:
            r=n-used;Sn=[O]*r;Un=zeros(r,n);Mn=zeros(n,r);Tn=eye(r)
        else:
            assert r*deg(s)<=N
            Sn,P=select(root,s,r);P=P[:2*n]
            assert iszero(P[n:]);tick("actual_top_projection_zero_bottom",n*r)
            ss,C,L,ds=modular_smith(P[:n],s)
            assert list(reversed(ss))==Sn
            Un=[];cols=[]
            for i,si in zip(reversed(range(r)),Sn):
                Un.append([rem(neg(x),si)for x in L[i]])
                cols.append([rem(div(x,ds[i]),si)for x in col(C,i)])
            Mn=tr(cols,n);Tn=[[rem(neg(x),Sn[j])for j,x in enumerate(row)]for row in pmul(Un,Mn)]
            for i,si in enumerate(Sn):
                if si==O:Tn[i][i]=O
            assert all(Tn[i][i]==O and all(not Tn[i][j]for j in range(i)) for i in range(r))
        # Verify the exact unreduced cross block formula against literal multiplications on B.
        start=2*n-used-r
        LS=eye(2*n);paste(LS,Un,start,0)
        RS=eye(2*n);paste(RS,Mn,0,start)
        for i in range(r):
            for j in range(r):RS[start+i][start+j]=Tn[i][j]
        Sc=[O]*start+Sn+[O]*used
        apparent=sdivcols(pmul(pmul(B,LS),RS),Sc)
        extra=[[neg(x)for x in row]for row in pmul(Un,M,len(S))]if S else zeros(r,0)
        T=[a+b for a,b in zip(Tn,extra)]+[([Z]*r+a)for a in T];U=Un+U;M=[a+b for a,b in zip(Mn,M)];S=Sn+S;used+=r
        Y=sdivcols(pmul(Q,M),S);W=sdivcols(mpadd(T,pmul(U,M)),S)
        B=zeros(2*n,2*n);paste(B,Q,0,0);paste(B,Y,0,2*n-used);paste(B,eye(n-used),n,n);paste(B,U,2*n-used,0);paste(B,W,2*n-used,2*n-used)
        assert B==apparent
        bs,Ub,Vb=smith(B);assert bs==[O]*(n+used)+f[:n-used]
        sb=bs[-1];invnum=pmul(Vb,pmul(diag([div(sb,z)for z in bs]),Ub))
        assert pmul(B,invnum)==diag([sb]*(2*n))
        for i in range(2*n):
            for j in range(2*n):
                if i>=n or j>=n:
                    assert not rem(invnum[i][j],sb);tick("deterministic_massaged_inverse_integral_entries")
        tick("deterministic_massager_stages");tick("literal_combined_shear_entries",4*n*n)
    assert S==f and deg(pdet(B))==0
    return S,M,Y
def emul(A,B,f):return redmat(pmul(A,B),f)
def blockscalar(S,f):
    m=len(S);d=deg(f);A=[[0]*(m*d)for _ in range(m*d)]
    for i in range(m):
        for j in range(m):
            for h in range(d):
                p=rem(mul(S[i][j],xr(h)),f)
                for q in range(d):A[i*d+q][j*d+h]=cf(p,q)
    return A
def dualpack(A,f):
    d=deg(f);return [[cf(rem(mul(x,xr(h)),f),d-1)for x in a for h in range(d)]for a in A]
def statepack(A,f):
    d=deg(f);return [[cf(x,h)for x in row]for row in A for h in range(d)]
def pinv_poly(A):
    fs,L,V=smith(A);assert fs==[O]*len(A);return pmul(V,L)
def merge_gauge(f,A,k):
    n=len(A);S=eye(n);Si=eye(n);B=[a[:]for a in A]
    active=[list(range(i,min(i+k,n)))for i in range(0,n,k)]
    while len(active)>1:
        nexts=[]
        for i in range(0,len(active),2):
            if i+1==len(active):nexts.append(active[i]);continue
            bank=active[i]+active[i+1];l=len(bank)
            if l<=k:nexts.append(bank);continue
            subA=[B[j][:]for j in bank];fs,L,V=smith(subA)
            Li=pinv_poly(L);P=eye(n);Pi=eye(n)
            for x,j in enumerate(bank):
                for y,h in enumerate(bank):P[j][h]=rem(L[x][y],f);Pi[j][h]=rem(Li[x][y],f)
            S=emul(P,S,f);Si=emul(Si,Pi,f);B=emul(P,B,f)
            assert iszero([B[j]for j in bank[k:]])
            tick("deterministic_group_merges");tick("gauge_inverse_module_entries",l*l)
            nexts.append(bank[:k])
        active=nexts
    assert emul(S,Si,f)==eye(n)==emul(Si,S,f)
    return S,Si,B,active[0]
def transport(f,U,V,k):
    m=len(U);d=deg(f);n=m*d
    S,Si,Up,A=merge_gauge(f,U,k);Vp=emul(V,Si,f)
    tail=[i for i in range(m)if i not in A]
    if tail:
        W,Wi,T,B=merge_gauge(f,tr([[row[j]for j in tail]for row in Vp]),k)
        P=eye(m);Pi=eye(m)
        # Reciprocal transpose for gauge on the dual V columns.
        for a,i in enumerate(tail):
            for b,j in enumerate(tail):P[i][j]=Wi[b][a];Pi[i][j]=W[b][a]
        S=emul(P,S,f);Si=emul(Si,Pi,f);Up=emul(P,Up,f);Vp=emul(Vp,Pi,f)
        active=set(A)|{tail[j]for j in B}
    else:active=set(A)
    assert all(not x for j,row in enumerate(Up)if j not in active for x in row)
    assert all(not row[j]for row in Vp for j in range(m)if j not in active)
    assert len(active)<=2*k
    St=blockscalar(S,f);Sit=blockscalar(Si,f)
    A0=mat(statepack(U,f),dualpack(V,f))
    assert mat(St,mat(A0,Sit))==mat(statepack(Up,f),dualpack(Vp,f))
    K=ident(n)
    for _ in range(n):
        i,j=R.sample(range(n),2);z=R.randrange(c.P)
        K[i]=[(a+z*b)%c.P for a,b in zip(K[i],K[j])]
    Ki=inv(K);Knew=mat(K,Sit);Kinew=mat(St,Ki)
    assert mat(Knew,Kinew)==ident(n)
    moments=[[cf(rem(xr(i+j),f),d-1)for j in range(d)]for i in range(d)]
    mi=inv(moments);Kdual=[[trim(vec(mi,a[j*d:(j+1)*d]))for j in range(m)]for a in K]
    assert dualpack(emul(Kdual,Si,f),f)==Knew
    Packed=[[trim([Ki[i*d+a][j]for a in range(d)])for j in range(n)]for i in range(m)]
    assert statepack(emul(S,Packed,f),f)==Kinew
    tick("deterministic_dense_reciprocal_entries",2*n*n);tick("both_gauge_actual_state_entries",n*n)
def main():
    old.reduced_massager=detcompact
    for prime in [2,3,5]:
        c.P=prime
        for rep in range(8):
            F=make_case(2+rep%3,rep);S,M,Y=detcompact(F);coord_ref(F,S,Y)
        for rep in range(5):
            n=3+rep%3;k=1+rep%2
            f=(R.randrange(c.P),1);F=[f]*n if rep==0 else [f,polyprod([f]*(n-1))]
            U=rnd(n,k);V=rnd(k,n)
            check_active(F,U,V,1+rep%3)
        for rep in range(10):
            k=1+rep%2;m=5+k;d=2+rep%2;f=polyprod([(R.randrange(c.P),1)for _ in range(d)])
            U=[[trim(R.randrange(c.P)for _ in range(d))for _ in range(k)]for _ in range(m)]
            V=[[trim(R.randrange(c.P)for _ in range(d))for _ in range(m)]for _ in range(k)]
            if rep%3==0: U=redmat([[mul(z,(0,1))for z in row]for row in U],f)
            if rep%4==0:U[0]=[Z]*k
            transport(f,U,V,k)
    print(json.dumps({"checks":c.C,"exact":True},sort_keys=True,indent=2))
if __name__=="__main__":main()
