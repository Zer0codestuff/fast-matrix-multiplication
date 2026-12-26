from fractions import Fraction as F
import random,json
from math import comb
C={}
def check(k,x):
    assert x,k
    C[k]=C.get(k,0)+1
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
rng=random.Random(1848)
for case in range(48):
    d=4+case%3;n=4+(case//3)%3;s=min(d,n);r=1+case%(s-1)
    Q=ort(d,rng);V=ort(n,rng)
    sig=[F(5+s-j,7) for j in range(s)]
    Drect=[[sig[i] if i==j and i<s else F(0) for j in range(n)] for i in range(d)]
    A=mm(mm(Q,Drect),tr(V));U=col(Q,range(r));Up=col(Q,range(r,s))
    Iv=None
    for shift in range(d):
        Z=[(shift+j)%d for j in range(min(d,r+1))]
        Usub=take(U,Z,range(r))
        if rank(Usub)==r:Iv=Z;break
    assert Iv
    J=mm(Usub,inv(gram(Usub)));Y=lift(J,Iv,d)
    check('literal_supported_test',mm(tr(Y),U)==I(r))
    R0=mm(tr(Up),A)
    D=mm(R0,tr(R0))
    Dsqrt=diag(sig[r:s]);G=mm(mm(mm(mm(Dsqrt,tr(Up)),Y),tr(Y)),mm(Up,Dsqrt))
    X=mm(mm(U,tr(Y)),A);E=sub(A,X)
    Er=mm(sub(Up,mm(mm(U,tr(Y)),Up)),R0)
    check('literal_oblique_residual',E==Er)
    check('exact_residual_rank',rank(E)==s-r and rank(X)==r)
    check('right_covariance_spectrum',eprofile(mm(E,tr(E)))[:s-r]==eprofile(add(D,G)))
    check('rank_psd_increment',rank(G)<=r)
    # Use arbitrary rational physical active Gram, then a supported multiplicative surrogate;
    # every Schur residual compares by exact projection and known scaled sandwich.
    M=F(8);K=add(scal(M*M,mm(U,tr(U))),mm(mm(Up,D),tr(Up)))
    Khat=add(K,scal(M*M/F(16),mm(col(U,[0]),tr(col(U,[0])))))
    KII=take(K,Iv,Iv)
    if rank(KII)==len(Iv):
        def sc(B):
            return sub(B,mm(mm(col(B,Iv),inv(take(B,Iv,Iv))),tr(col(B,Iv))))
        # Verify both exact Loewner bounds via all principal minors of the
        # actual nontrivial rational differences, including zero eigenvalues.
        import itertools
        L=sc(K);H=sc(Khat)
        for Dtest in (sub(H,L), sub(scal(F(17,16),L),H)):
            for j in range(1,d+1):
                for S in itertools.combinations(range(d),j):
                    check('schur_multiplicative_literal',determinant(take(Dtest,S,S))>=0)
        N0=mm(inv(take(Khat,Iv,Iv)),mm(take(Khat,Iv,range(d)),U))
        Y0=lift(N0,Iv,d)
        if rank(mm(tr(Y0),U))==r:
            Yh=mm(Y0,tr(inv(mm(tr(Y0),U))))
            check('exact_rational_test_normalization',mm(tr(Yh),U)==I(r))
            E2=sub(A,mm(mm(U,tr(Yh)),A))
            check('exact_normalized_residual_rank',rank(E2)==s-r)
    # Genuine rank-r column and row subsets of the original dense matrix,
    # nonorthonormal rational chart and exact support-normalization.
    Cb=col(A,list(range(r)))
    if rank(Cb)==r:
        P0=mm(mm(Cb,inv(gram(Cb))),tr(Cb))
        Yidx=next(([(j+i)%d for i in range(r)] for j in range(d) if rank(take(Cb,[(j+i)%d for i in range(r)],range(r)))==r),None)
        if Yidx:
            Csub=take(Cb,Yidx,range(r));H0=inv(Csub)
            Xcur=mm(mm(Cb,H0),take(A,Yidx,range(n)))
            check('actual_both_original_subsets',rank(Xcur)==r and rank(sub(A,Xcur))==s-r)
            check('actual_cur_selected_row_interpolation',take(Xcur,Yidx,range(n))==take(A,Yidx,range(n)))
            check('actual_cur_selected_column_interpolation',col(Xcur,range(r))==Cb)
    # PSD Nyström: same rational symmetric B, literal Gram and projector identities.
    q=4+case%3;Q=ort(q,rng); s2=q-(case%2);B=mm(mm(Q,diag([F(q-i,case%5+1) if i<s2 else F(0) for i in range(q)])),tr(Q))
    K=mm(B,B)
    idx=list(range(min(s2,1+case%(q-1))))
    Bu=col(B,idx)
    if rank(Bu)<len(idx):continue
    P=mm(mm(Bu,inv(gram(Bu))),tr(Bu));Ck=col(K,idx)
    Nys=mm(mm(Ck,inv(take(K,idx,idx))),tr(Ck))
    check('literal_nystrom_projection',Nys==mm(mm(B,P),B))
    res=sub(K,Nys);bp=mm(sub(I(q),P),B)
    check('literal_psd_residual_gram',res==gram(bp))
    rr=min(r,len(idx));J=col(I(len(idx)),range(rr))
    Fbank=mm(Bu,J);T=mm(mm(Fbank,inv(gram(Fbank))),tr(Fbank))
    X=mm(mm(mm(Ck,J),inv(mm(mm(tr(J),take(K,idx,idx)),J))),mm(tr(J),tr(Ck)))
    check('exact_rank_restricted_psd',X==mm(mm(B,T),B) and rank(X)==rr)
    check('exact_psd_residual_rank',rank(sub(K,X))==s2-rr)
    # any dominated contraction along this range gives residual difference explicitly Gram PSD
    W=scal(F(2,3),X)
    check('dominated_contraction_difference',sub(sub(K,W),sub(K,X))==scal(F(1,3),X))
print(json.dumps(C,sort_keys=True,indent=2))
