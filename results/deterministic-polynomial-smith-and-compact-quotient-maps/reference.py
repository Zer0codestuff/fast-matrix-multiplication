#!/usr/bin/env python3
"""Exact tests over F2/F3/F5; intentionally elementary, no fast runtime claims."""
import core as c
from core import *
from fractions import Fraction
def rem(a,b):return divmodp(a,b)[1]
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return monic(a) if a else Z
def xgcd(a,b):
    u,v=O,Z;w,z=Z,O
    while b:
        q,r=divmodp(a,b);a,b=b,r
        u,w=w,sub(u,mul(q,w));v,z=z,sub(v,mul(q,z))
    if not a:return Z,Z,Z
    h=cn(pow(a[-1],-1,c.P));return mul(a,h),mul(u,h),mul(v,h)
def diag(fs):return [[f if i==j else Z for j in range(len(fs))] for i,f in enumerate(fs)]
def mpadd(A,B):return [[add(x,y) for x,y in zip(a,b)]for a,b in zip(A,B)]
def rowadd(A,i,j,q): A[i]=[add(x,mul(q,y))for x,y in zip(A[i],A[j])]
def coladd(A,i,j,q):
    for a in A:a[i]=add(a[i],mul(q,a[j]))
def swapcol(A,i,j):
    for a in A:a[i],a[j]=a[j],a[i]
def scale_row(A,i,h):A[i]=[mul(h,x) for x in A[i]]
def smith(A):
    A=[a[:] for a in A]; n=len(A);m=len(A[0]); orig=[a[:] for a in A]; U=eye(n);V=eye(m)
    for k in range(min(n,m)):
        pos=next(((i,j)for i in range(k,n)for j in range(k,m) if A[i][j]),None)
        if pos is None:break
        i,j=pos; A[k],A[i]=A[i],A[k];U[k],U[i]=U[i],U[k];swapcol(A,k,j);swapcol(V,k,j)
        while True:
            restart=False
            for i in range(k+1,n):
                if A[i][k]:
                    q,r=divmodp(A[i][k],A[k][k]);rowadd(A,i,k,neg(q));rowadd(U,i,k,neg(q))
                    if r:
                        A[i],A[k]=A[k],A[i];U[i],U[k]=U[k],U[i];restart=True;break
            if restart:continue
            for j in range(k+1,m):
                if A[k][j]:
                    q,r=divmodp(A[k][j],A[k][k]);coladd(A,j,k,neg(q));coladd(V,j,k,neg(q))
                    if r:swapcol(A,j,k);swapcol(V,j,k);restart=True;break
            if restart:continue
            pos=next(((i,j)for i in range(k+1,n)for j in range(k+1,m)if rem(A[i][j],A[k][k])),None)
            if pos is None:break
            i,j=pos;rowadd(A,k,i,O);rowadd(U,k,i,O)
        h=cn(pow(A[k][k][-1],-1,c.P));scale_row(A,k,h);scale_row(U,k,h)
    fs=[A[i][i]for i in range(min(n,m))]
    assert A==[[fs[i] if i==j and i<len(fs) else Z for j in range(m)] for i in range(n)]
    assert pmul(pmul(U,orig),V)==A
    assert deg(pdet(U))==deg(pdet(V))==0
    assert all(not x or (y and not rem(x,y)) for x,y in zip(fs[1:],fs[:-1]))
    tick("independent_smith_entries",n*m)
    return fs,U,V
def rowreduce(A):
    A=[a[:] for a in A];n=len(A);orig=[a[:] for a in A];U=eye(n)
    while True:
        e=[max(map(deg,a)) for a in A]
        assert min(e)>=0
        lead=[[cf(x,h)for x in a]for h,a in zip(e,A)]
        N=null(tr(lead),n)
        if not N:break
        z=N[0];j=max((i for i in range(n)if z[i]),key=lambda i:e[i]);h=pow(z[j],-1,c.P)
        for i in range(n):
            if i!=j and z[i]:
                t=(0,)*(e[j]-e[i])+cn(h*z[i]);rowadd(A,j,i,t);rowadd(U,j,i,t)
        assert max(map(deg,A[j]))<e[j]
        tick("row_reduce_degree_decreases")
    assert pmul(U,orig)==A and deg(pdet(U))==0
    return A
def sdivcols(A,S):return [[div(x,s)for x,s in zip(a,S)]for a in A]
def bound(A):return max((deg(x)for a in A for x in a),default=-1)
def projection(B,s,a,m):
    RR=rowreduce(B);fs,U,V=smith(RR);J=poly(rnd(len(B),a))
    assert all(not rem(s,f) for f in fs)
    P0=pmul(V,pmul(diag([div(s,f)for f in fs]),pmul(U,J)))
    assert pmul(RR,P0)==[[mul(s,x)for x in a]for a in J]
    assert bound(P0)<=deg(s)
    tick("proper_projection_entries",len(B)*a)
    P=[[rem(x,s)for x in a]for a in P0]
    assert all(not x for row in P[m:]for x in row)
    tick("integral_bottom_projection_entries",len(B[m:])*a)
    return P[:m]
def unit_normalizer(a,s):
    d=gcd(a,s)
    if d==s:return d,O
    a1=div(a,d);s1=div(s,d);g,u,_=xgcd(a1,s1);assert g==O
    v=s
    # Remove all primes shared with s1 without factoring.
    while True:
        g=gcd(v,s1)
        if g==O:break
        v=div(v,g)
    if v!=O:
        g,al,be=xgcd(s1,v);assert g==O
        u=rem(add(mul(mul(u,be),v),mul(al,s1)),s)
    assert gcd(u,s)==O and rem(sub(mul(a,u),d),s)==Z
    return d,u
def reduced_massager(Q):
    n=len(Q);f,_,_=smith(Q);M=zeros(n,0);U=[];T=[];S=[];B=eye(2*n);paste(B,Q,0,0); # overwrite identity, not add
    for i in range(n):
        for j in range(n):B[i][j]=Q[i][j]
    used=0
    while used<n:
        r=min(used+1,n-used);s=f[n-used-1];desired=f[n-used-r:n-used]
        if s==O:
            r=n-used;desired=f[:r];Un=zeros(r,n);Mn=zeros(n,r);Tn=eye(r);Sn=[O]*r
        else:
            for attempt in range(100):
                a=min(n+3,4*r+3);P1=projection(B,s,a,n)
                ds,L,V=smith(P1)
                ds=[gcd(x,s)for x in ds]
                # Always select r smallest d, corresponding to largest s/d.
                if sorted([div(s,ds[i])for i in range(r)],key=deg)==desired: # degrees may tie only equal in a chain
                    # Recompute raw diagonal to obtain unit normalizers.
                    raw,L,V=smith(P1)
                    P1V=pmul(P1,V)
                    idx=list(reversed(range(r)));Sn=[div(s,ds[i])for i in idx];assert Sn==desired
                    Un=[];cols=[]
                    for i,si in zip(idx,Sn):
                        d,u=unit_normalizer(raw[i],s)
                        assert d==ds[i]
                        col=[rem(mul(row[i],u),s)for row in P1V]
                        cols.append([rem(div(x,d),si)for x in col])
                        # U' P1 W = -d, W column multiplied by u: scale corresponding left by inverse u.
                        gg,ui,_=xgcd(u,s);assert gg==O
                        Un.append([rem(neg(mul(ui,x)),si) for x in L[i]])
                    Mn=tr(cols,n);Tn=[[rem(neg(x),Sn[j])for j,x in enumerate(row)]for row in pmul(Un,Mn)]
                    for i,si in enumerate(Sn):
                        if si==O:Tn[i][i]=O
                    assert all(Tn[i][i]==O and all(not Tn[i][j]for j in range(i)) for i in range(r))
                    break
                tick("rejected_random_projections")
            else:raise AssertionError("failed maximal projection")
        extra=[[rem(neg(x),S[j])for j,x in enumerate(row)]for row in pmul(Un,M,len(S))] if S else zeros(r,0)
        T=[a+b for a,b in zip(Tn,extra)]+[([Z]*r+a)for a in T];U=Un+U;M=[a+b for a,b in zip(Mn,M)];S=Sn+S;used+=r
        Y=sdivcols(pmul(Q,M),S);W=sdivcols(mpadd(T,pmul(U,M)),S)
        B=zeros(2*n,2*n);paste(B,Q,0,0);paste(B,Y,0,2*n-used);paste(B,eye(n-used),n,n);paste(B,U,2*n-used,0);paste(B,W,2*n-used,2*n-used)
        bs,_,_=smith(B);assert bs==[O]*(n+used)+f[:n-used]
        # Verify inverse entire bottom and right columns via independent Smith-derived numerator.
        fsb,Ub,Vb=smith(B);sb=fsb[-1]
        invnum=pmul(Vb,pmul(diag([div(sb,z)for z in fsb]),Ub))
        assert pmul(B,invnum)==diag([sb]*(2*n))
        for i in range(2*n):
            for j in range(2*n):
                if i>=n or j>=n:
                    assert not rem(invnum[i][j],sb);tick("massaged_integral_inverse_entries")
        tick("dyadic_massager_stages");tick("massager_exact_integral_quotients",2*n*used)
    assert S==f and deg(pdet(B))==0
    return S,M,Y
def inv(A):
    n=len(A);B,piv=rref([a+b for a,b in zip(A,ident(n))],2*n);assert piv==list(range(n));return [a[n:]for a in B]
def flatten(a,S):return [cf(x,i)for x,s in zip(a,S)for i in range(deg(s))]
def unflatten(v,S):
    out=[];o=0
    for s in S:d=deg(s);out.append(trim(v[o:o+d]));o+=d
    return out
def mulvec(A,v):return [x[0]for x in pmul(A,[[x]for x in v])]
def coord_ref(Q,S,Y):
    f,U,V=smith(Q);assert f==S
    E=pmul(U,Y);cols=[]
    for i,s in enumerate(S):
        for j in range(deg(s)):
            cols.append(flatten([rem(mul(row[i],(0,)*j+O),f)for row,f in zip(E,S)],S))
    if not cols:return zeros(len(S),len(S))
    EI=inv(tr(cols));L=tr([unflatten(vec(EI,flatten([rem(row[j],s)for row,s in zip(U,S)],S)),S)for j in range(len(S))])
    assert [[rem(x,s)for x in row]for row,s in zip(pmul(L,Q),S)]==zeros(len(S),len(S))
    assert [[rem(x,s)for x in row]for row,s in zip(pmul(L,Y),S)]==[[rem(x,s)for x in row]for row,s in zip(eye(len(S)),S)]
    tick("inverse_relation_coefficients",sum(deg(s)*len(S)for s in S))
    return L
def companion(f):
    d=deg(f);A=[[0]*d for _ in range(d)]
    for j in range(d-1):A[j+1][j]=1
    for i in range(d):A[i][-1]=-cf(f,i)%c.P
    return A
def blockdiag(F):
    n=sum(map(deg,F));A=[[0]*n for _ in range(n)];o=0
    for f in F:
        B=companion(f);d=len(B)
        for i in range(d):A[o+i][o:o+d]=B[i]
        o+=d
    return A
def chunk(F,U,V,D):
    n=sum(map(deg,F)); k=len(V);chunks=[]; fs=[];o=0
    for f in F:
        d=deg(f);fs.extend(f[:-1])
        for a in range(o,o+d,D):chunks.append((a,min(a+D-1,o+d-1),o+d-1,o))
        o+=d
    m=len(chunks)+k;W=zeros(n,m);Q=zeros(m,m);Bmap=zeros(m,n);xi={r:i for i,(l,r,w,o) in enumerate(chunks)}
    for j,(l,r,w,o) in enumerate(chunks):
        W[r][j]=O
        for p in range(r-1,l-1,-1):
            W[p]=[mul(X,x)for x in W[p+1]]
            W[p][xi[w]]=add(W[p][xi[w]],cn(fs[p+1]))
            for a in range(k):W[p][len(chunks)+a]=sub(W[p][len(chunks)+a],cn(U[p+1][a]))
        Q[j]=[mul(X,x)for x in W[l]]
        if l>o:Q[j][xi[l-1]]=sub(Q[j][xi[l-1]],O)
        Q[j][xi[w]]=add(Q[j][xi[w]],cn(fs[l]))
        for a in range(k):Q[j][len(chunks)+a]=sub(Q[j][len(chunks)+a],cn(U[l][a]))
        for p in range(l,r+1):Bmap[j][p]=(0,)*(p-l)+O
    for a in range(k):
        j=len(chunks)+a;Q[j][j]=O
        for i in range(n):
            for z in range(m):Q[j][z]=sub(Q[j][z],mul(cn(V[a][i]),W[i][z]))
        for l,r,w,o in chunks:
            for p in range(l+1,r+1):
                for i in range(l,p):
                    Bmap[j][p]=sub(Bmap[j][p],mul(cn(V[a][i]),(0,)*(p-1-i)+O))
    return Q,W,Bmap,chunks
def laurent(num,s,h):
    d=deg(s);rev=[cf(s,d-i)for i in range(d+1)]
    # Coefficient x^{-j}, allow polynomial part through degree num - d.
    q=[]
    for i in range(max(0,deg(num)-d)+h+1):
        idx=max(0,deg(num)-d)+d-i
        q.append((cf(num,idx)-sum(rev[j]*q[i-j] for j in range(1,min(d,i)+1)))%c.P)
    return q[max(0,deg(num)-d)+1:max(0,deg(num)-d)+h+1]
def matpow(A,e):
    B=ident(len(A))
    while e:
        if e%2:B=mat(B,A)
        A=mat(A,A);e//=2
    return B
def evaluate_rhs(A,cols):
    n=len(A);v=[0]*n
    for j in range(max(map(deg,cols))+1):
        u=vec(matpow(A,j),[cf(p,j)for p in cols])
        v=[(a+b)%c.P for a,b in zip(v,u)]
    return v
def check_active(F,U,V,D):
    n=sum(map(deg,F));k=len(V)
    G=[[ (x+y)%c.P for x,y in zip(a,b)]for a,b in zip(blockdiag(F),mat(U,V))]
    Q,W,Bmap,chunks=chunk(F,U,V,D);m=len(Q)
    assert monic(pdet(Q))==monic(pdet(pmat(G,list(range(n)))))
    S,M,Y=reduced_massager(Q);L=coord_ref(Q,S,Y)
    P=pmul(W,M);fcols=[];lcols=[]
    for i,s in enumerate(S):
        d=deg(s)
        if not d:continue
        rhs=[Z]*n
        for j,(l,r,w,o) in enumerate(chunks):rhs[l]=Y[j][i]
        for j in range(n):
            for a in range(k):rhs[j]=add(rhs[j],mul(cn(U[j][a]),Y[len(chunks)+a][i]))
        g=evaluate_rhs(G,rhs)
        for j in range(d):fcols.append(vec(matpow(G,j),g))
        lcols.extend(tr([laurent(row[i],s,d)for row in P]))
    assert fcols==lcols
    K=tr(fcols);assert mat(G,K)==mat(K,blockdiag(S))
    Kinv=tr([flatten([rem(x,s)for x,s in zip(mulvec(L,[a[j]for a in Bmap]),S)],S)for j in range(n)])
    assert mat(K,Kinv)==mat(Kinv,K)==ident(n)
    tick("literal_forward_and_inverse_entries",2*n*n);tick("literal_companion_entries",n*n)
def check_merge(f,g):
    d=gcd(f,g);F=div(f,d);G=div(g,d);one,a,b=xgcd(F,G);assert one==O;l=mul(f,G)
    T=[[O,neg(O)],[mul(b,G),mul(a,F)]];Ti=[[mul(a,F),O],[neg(mul(b,G)),O]]
    assert pmul(T,Ti)==eye(2)
    for _ in range(10):
        u=trim(R.randrange(c.P)for _ in range(deg(f)));v=trim(R.randrange(c.P)for _ in range(deg(g)))
        z=[rem(x,m)for x,m in zip(mulvec(T,[u,v]),[d,l])]
        assert [rem(x,m)for x,m in zip(mulvec(Ti,z),[f,g])]==[u,v]
        tick("gcd_lcm_actual_module_roundtrips")
def main():
    for prime in [2,3,5]:
        c.P=prime
        # Exact proper projections for arbitrary unreduced polynomial matrices with known noncyclic factors.
        for rep in range(8):
            n=2+rep%3;F=[];f=O
            for j in range(n):
                if R.randrange(3): f=mul(f,(R.randrange(c.P),1))
                F.append(f)
            A=diag(F)
            for _ in range(n+2):
                i,j=R.sample(range(n),2);p=trim(R.randrange(c.P)for _ in range(2));rowadd(A,i,j,p);coladd(A,j,i,p)
            S,M,Y=reduced_massager(A);assert S==F;coord_ref(A,S,Y);tick("full_compact_quotient_instances")
        for rep in range(5):
            n=3+rep%3;k=1+rep%2
            # At least one repeated/inseparable and one genuinely updated fixture, no spectral factorization.
            f=(R.randrange(c.P),1);F=[f]*n if rep==0 else [f,polyprod([f]*(n-1))]
            U=rnd(n,k);V=rnd(k,n)
            if rep==0:U=[[0]*k for _ in range(n)]
            check_active(F,U,V,1+rep%3)
        for rep in range(24):
            f=polyprod([(R.randrange(c.P),1) for _ in range(1+rep%3)])
            g=polyprod([(R.randrange(c.P),1) for _ in range(1+(rep+1)%4)])
            check_merge(f,g)
    print(json.dumps({"checks":c.C,"exact":True},sort_keys=True,indent=2))
if __name__=="__main__":main()
