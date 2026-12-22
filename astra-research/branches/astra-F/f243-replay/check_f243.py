#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f242-replay'/'check_f242.py'
prefix=src.read_text().split('def enumerate_small(')[0]
exec(compile(prefix,str(src),'exec'))
def zmat(m,n):return [[Q(0)]*n for _ in range(m)]
def add(A,B,t=1):
    return [[x+t*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def det(A):
    A=[list(a) for a in A];d=Q(1)
    for k in range(len(A)):
        i=next((i for i in range(k,len(A)) if A[i][k]),None)
        if i is None:return Q(0)
        if i!=k:A[i],A[k]=A[k],A[i];d=-d
        q=A[k][k];d*=q;A[k]=[x/q for x in A[k]]
        for i in range(k+1,len(A)):
            u=A[i][k]
            if u:A[i]=[x-u*y for x,y in zip(A[i],A[k])]
    return d
def stack(A,B):return [a+b for a,b in zip(A,B)]
def bdiag(A,B):return stack(A,zmat(len(A),len(B)))+stack(zmat(len(B),len(A)),B)
def nscale(A,t):return [[t*x for x in a] for a in A]
def flat(A):return [x for a in A for x in a]
def kron(A,B):return [[x*y for x in a for y in b] for a in A for b in B]
def colmat(vs):return list(map(list,zip(*vs)))
def fromflat(a,n):return [a[j:j+n] for j in range(0,len(a),n)]
def ker_rref(A,p=None):
    if p:A=[[mod(x,p) for x in a] for a in A]
    else:A=[list(a) for a in A]
    n=len(A[0]);l=0;P=[]
    for j in range(n):
        i=next((i for i in range(l,len(A)) if A[i][j]),None)
        if i is None:continue
        A[l],A[i]=A[i],A[l];u=pow(A[l][j],-1,p) if p else 1/A[l][j]
        A[l]=[(x*u)%p if p else x*u for x in A[l]]
        for i in range(len(A)):
            if i==l or not A[i][j]:continue
            u=A[i][j];A[i]=[(x-u*y)%p if p else x-u*y for x,y in zip(A[i],A[l])]
        l+=1;P.append(j)
    C=[j for j in range(n) if j not in P]
    K=[[Q(i==j) for j in C] for i in range(n)]
    for i,j in enumerate(P):K[j]=[-A[i][c] for c in C]
    return P,K
def unit_ker(A,p):
    A=[list(a) for a in A];n=len(A[0]);l=0;P=[]
    for j in range(n):
        i=next((i for i in range(l,len(A)) if mod(A[i][j],p)),None)
        if i is None:continue
        A[l],A[i]=A[i],A[l];u=1/A[l][j]
        A[l]=[x*u for x in A[l]]
        for i in range(len(A)):
            if i==l or not A[i][j]:continue
            u=A[i][j];A[i]=[x-u*y for x,y in zip(A[i],A[l])]
        l+=1;P.append(j)
    assert not any(v for a in A[l:] for v in a)
    C=[j for j in range(n) if j not in P]
    K=[[Q(i==j) for j in C] for i in range(n)]
    for i,j in enumerate(P):K[j]=[-A[i][c] for c in C]
    return P,K
def strictsolve(A,B,X,Y,p,seed):
    n=len(A);Id=ident(n)
    M=stack(kron(X,Id),nscale(kron(Id,tr(A)),-1))+stack(kron(Y,Id),nscale(kron(Id,tr(B)),-1))
    K1=ker_rref(M,p)[0];rr,K=unit_ker(M,p)
    assert len(rr)==len(K1)==2*n*n-n
    assert all(v.denominator%p for a in K for v in a)
    rng=Random(seed); tries=0
    while True:
        tries+=1; w=[Q(rng.randrange(p)) for _ in range(n)]
        z=[sum(u*v for u,v in zip(a,w)) for a in K]
        P=fromflat(z[:n*n],n);Q0=fromflat(z[n*n:],n)
        if mod(det(P),p) and mod(det(Q0),p):break
        assert tries<700
    assert mm(X,P)==mm(Q0,A)
    assert mm(Y,P)==mm(Q0,B)
    for k in (1,2,7):
        assert [[mod(v,p**k) for v in a] for a in mm(X,P)]==[[mod(v,p**k) for v in a] for a in mm(Q0,A)]
        assert [[mod(v,p**k) for v in a] for a in mm(Y,P)]==[[mod(v,p**k) for v in a] for a in mm(Q0,B)]
    return dict(kernel_dimension=n,unit_intertwiner_trials=tries,exact_intertwiner_coefficients=2*n*n)
def emit(p,ff,jinf,epsilon,strict,seed):
    nf=len(ff)-1;n=nf+jinf;s=(n-(p+1)+p-1)//p
    assert s>=1
    F0=pell(ff,[Q(1)]+[Q(0)]*(jinf-1)+[Q(epsilon)])
    F=F0+[Q(0)]*(n+1-len(F0))
    Df=nscale(companion(ff),-1)
    Ni=companion([Q(epsilon)]+[Q(0)]*(jinf-1)+[Q(1)])
    A=bdiag(ident(nf),nscale(Ni,-1))
    B=bdiag(Df,ident(jinf))
    u=n-p*s-1
    assert 1<=u<=p
    roots=[a for a in range(p) if mod(val(F,a),p)==0];assert len(roots)==p
    extra=roots[:u]
    DD=prod_tags(extra);Q0,R=dive(F,DD)
    h=[[[Q(0)] for _ in range(s)] for _ in range(s)]
    for a in range(s-1):
        h[a][a]=[Q(0)]*p+[Q(1)];h[a+1][a]=[Q(-1)]
    for a in range(s):
        chunk=Q0[p*a:(p*(a+1) if a+1<s else None)]
        h[a][-1]=pell(DD,chunk or [Q(0)])
        if not a:h[a][-1]=plus(h[a][-1],R)
    U=zmat(n,s);V=zmat(s,n);sc=[]
    j=0;kk=[]
    for a in range(s):
        finite=list(range(p))+( [p+x for x in extra] if a+1==s else [] )
        base=prod_tags(finite)
        ell=[Q(1),Q(epsilon)] if a+1==s else [Q(1)]
        total=pell(base,ell)
        rem=[plus(h[i][a],total,-1 if i==a else 0) for i in range(s)]
        for t in finite:
            qi,r0=dive(total,[Q(-t),Q(1)]);assert not any(r0)
            w=[val(h[i][a],t)/val(qi,t) for i in range(s)]
            assert all(x.denominator%p for x in w)
            rem=[plus(a,qi,-x) for a,x in zip(rem,w)]
            sc.append((Q(1),Q(-t)))
            if a+1==s and t in extra:
                assert not any(w[1:]);U[j][a]=w[0];V[0][j]=Q(1);kk.append(w[0])
            else:
                U[j][a]=Q(1)
                for i,x in enumerate(w):V[i][j]=x
            j+=1
        if a+1<s:assert not any(x for rr in rem for x in rr)
        else:
            sc.append((Q(epsilon),Q(1)));U[j][a]=Q(1)
            for i,z in enumerate(rem):
                w,rr=dive(z,base)
                assert len(w)==1 and not any(rr) and w[0].denominator%p
                V[i][j]=w[0]
            j+=1
    assert j==n
    A2=zmat(n,n);B2=mm(U,V)
    for j,(aa,bb) in enumerate(sc):A2[j][j]=aa;B2[j][j]+=bb
    assert det(A2)==epsilon and det(A)==epsilon
    for x in range(n+1):
        assert det(add(nscale(A2,x),B2))==val(F,x)==det(add(nscale(A,x),B))
    for x in list(range(p))+[None]:
        dA=A2 if x is None else add(nscale(A2,x),B2)
        assert rankp([[mod(v,p) for v in a] for a in dA],p)==n-1
    cert=strictsolve(A,B,A2,B2,p,seed) if strict else {}
    return dict(p=p,n=n,rank=n+s,epsilon=epsilon,doubled_tags=u,zero_unshifted_weights=sum(not x for x in kk),exact_determinant_points=n+1,all_base_slices_rank=n-1,**cert)
cases=[]
for p,blocks,dinf,delta,strict in [
    (2,[(0,1),(1,1)],2,0,True),
    (2,[(0,1),(1,1)],2,2,True),
    (2,[(0,2),(1,1)],2,4,True),
    (2,[(0,2),(1,2)],2,0,True),
    (2,[(0,3),(1,2)],2,2,True),
    (3,[(0,2),(1,2),(2,2)],3,9,False),
    (5,[(0,1),(1,1),(2,1),(3,1),(4,1)],5,25,False),
]:
    ff=prod_tags([x for x,c in blocks for _ in range(c)])
    if delta:ff[0]+=p
    cases.append(emit(p,ff,dinf,delta,strict,5478+len(cases)))
print(json.dumps(dict(status='PASS',fixtures=cases),indent=2))
