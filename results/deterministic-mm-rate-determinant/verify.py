#!/usr/bin/env python3
"""Exact finite replay of the new projected-Hankel algorithm.
The fast BLS massager is a cited external primitive, not implemented here:
known valid reduced massager tuples are synthesized and checked literally.
All modular arithmetic, packed polynomial products, signed recovery, PLU
lifts, recurrence and final determinant comparisons are actual integers.
The reference MM/packed MM loops are deliberately classical small fixtures.
"""
import itertools, json, math, random
from collections import Counter

C = Counter()
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def zero(n,m=None): return [[0]*(n if m is None else m) for _ in range(n)]
def mm(A,B,mod=None):
    n,k,m=len(A),len(B),len(B[0]); out=zero(n,m)
    for i in range(n):
        for h in range(k):
            a=A[i][h]
            if a:
                for j in range(m): out[i][j]+=a*B[h][j]
    return out if mod is None else [[x%mod for x in row] for row in out]
def modmat(A,d): return [[x%d for x in r] for r in A]
def madd(A,B,mod=None):
    return [[(x+y)%mod if mod else x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def mneg(A,mod=None): return [[-x if mod is None else (-x)%mod for x in r] for r in A]
def sc(A,d): return [[d*x for x in r] for r in A]
def sub(A,r,c): return [[A[i][j] for j in c] for i in r]
def center(x,p):
    x%=p; return x-p if x>=p//2 else x
def det(A):
    """Independent exact Bareiss with row pivoting."""
    A=[r[:] for r in A]; n=len(A); prev=1; sign=1
    for k in range(n-1):
        z=next((j for j in range(k,n) if A[j][k]),None)
        if z is None:return 0
        if z!=k:A[k],A[z]=A[z],A[k];sign=-sign
        a=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=A[i][j]*a-A[i][k]*A[k][j]
                assert v%prev==0; A[i][j]=v//prev
        for i in range(k+1,n):A[i][k]=0
        prev=a
    return sign*A[-1][-1] if n else 1
def charpoly(A):
    """Independent integral Faddeev-LeVerrier, high-to-low then reverse."""
    n=len(A); T=eye(n); coeff=[1]
    for k in range(1,n+1):
        T=mm(A,T); tr=sum(T[i][i] for i in range(n));assert tr%k==0
        c=-tr//k;coeff.append(c)
        for i in range(n):T[i][i]+=c
    assert not any(x for row in T for x in row)
    return coeff[::-1]
def inv2(A):
    n=len(A); U=[[(x&1) for x in row]+I for row,I in zip(A,eye(n))]
    for k in range(n):
        j=next((j for j in range(k,n) if U[j][k]),None)
        if j is None:return None
        U[k],U[j]=U[j],U[k]
        for i in range(n):
            if i!=k and U[i][k]:U[i]=[x^y for x,y in zip(U[i],U[k])]
    return [r[n:] for r in U]
def plu2(A):
    """Literal row-pivoted PLU over F2, and integer lift of its factors."""
    n=len(A); U=modmat(A,2); L=eye(n); order=list(range(n)); sign=1
    for k in range(n):
        j=next(j for j in range(k,n) if U[j][k])
        if j!=k:
            U[k],U[j]=U[j],U[k]; order[k],order[j]=order[j],order[k]
            L[k][:k],L[j][:k]=L[j][:k],L[k][:k];sign=-sign
        for i in range(k+1,n):
            if U[i][k]:L[i][k]=1;U[i]=[x^y for x,y in zip(U[i],U[k])]
    P=zero(n)
    for i,j in enumerate(order):P[j][i]=1
    W=mm(mm(P,L),U);assert modmat(W,2)==modmat(A,2)
    assert det(W)==sign; C["PLU_lift_cells"]+=n*n
    return W,sign
def pad(A,n):
    m=len(A); W=eye(n)
    for i in range(m): W[i][:m]=A[i]
    return W

def packprod(A,B,u,length):
    """Actual Kronecker-packed matrix multiplication and digit extraction."""
    m=len(A[0]); q=1<<u
    w=2*u+(m*max(len(A),len(B))+1).bit_length()+2
    mask=(1<<w)-1
    def pack(X):
        Z=zero(m)
        for G in X[::-1]:
            for i in range(m):
                for j in range(m):
                    Z[i][j]=(Z[i][j]<<w)+(G[i][j]%q)
        return Z
    Z=mm(pack(A),pack(B)); out=[]
    for k in range(length):
        out.append([[((x>>(w*k))&mask)%q for x in row] for row in Z])
    C["packed_products"]+=1;C["packed_output_cells"]+=length*m*m
    return out

def hankel_action(H,x,u):
    d=len(x)
    z=packprod(H[:2*d-1],x[::-1],u,2*d-1)
    # Need last middle index 2d-2 within requested output.
    return z[d-1:2*d-1]
def hsolve(H,R,u):
    d=len(R);m=len(R[0]);mod=1<<u
    C["lift_nodes"]+=1
    if u==1:return [modmat(x,2) for x in R[::-1]]
    v=(u+1)//2
    x=hsolve(H,[modmat(r,1<<v) for r in R],v)
    Hx=hankel_action(H,x,u)
    W=[madd(r,mneg(h),mod) for r,h in zip(R,Hx)]
    assert all(a%(1<<v)==0 for w in W for row in w for a in row)
    C["exact_residual_divisions"]+=d*m*m
    y=hsolve(H,[[[a>>v for a in row] for row in w] for w in W],u-v)
    return [madd(a,sc(b,1<<v),mod) for a,b in zip(x,y)]

def extend(H,D,u,tau):
    d=len(D);m=len(D[0]);q=1<<u
    Q=[eye(m)]+D[::-1]
    P=packprod(H[:d],Q,u,d)
    R=[eye(m)]; l=1
    while l<tau:
        ll=min(tau,2*l)
        QR=packprod(Q[:ll],R,u,ll)
        neg=[mneg(a,q) for a in QR]
        neg[0]=madd(neg[0],sc(eye(m),2),q)
        R=packprod(R,neg,u,ll)
        # Verify actual inverse through this truncated length.
        test=packprod(Q[:ll],R,u,ll)
        assert test[0]==eye(m) and all(not any(x for row in z for x in row) for z in test[1:])
        C["Newton_inverse_cells"]+=ll*m*m; l=ll
    return packprod(P,R,u,tau)

def core(B):
    n=len(B);N=1<<(n-1).bit_length();B=pad(B,N)
    assert modmat(B,2)==eye(N)
    M=zero(N)
    for j in range(N):M[(j+1)%N][j]=1
    L=mm(B,M)
    b=max(2,max(sum(abs(x) for x in r) for r in L).bit_length()+1)
    # independent literal power bank for the finite replay only, not the algorithm
    powers=[eye(N)]
    for k in range(1,2*N):powers.append(mm(powers[-1],L))
    H=[eye(N),L];m=N;d=1
    while True:
        xs=list(range(d-1,N,d)); ys=list(range(0,N,d))
        assert len(H)==2*d
        assert H==[sub(powers[k],xs,ys) for k in range(2*d)]
        for k in range(2*d-1):
            assert modmat(H[k],2)==(eye(m) if k==d-1 else zero(m))
            C["reversal_block_cells"]+=m*m
        u=4*d*b+4;q=1<<u
        # The literal recurrence is solved with exactly the prescribed precision.
        D=hsolve(H,[mneg(r,q) for r in H[d:2*d]],u)
        assert hankel_action(H,D,u)==[mneg(r,q) for r in H[d:2*d]]
        C["Hankel_solution_cells"]+=d*m*m;C["levels"]+=1
        if m==1:
            p=[center(z[0][0],q) for z in D]+[1]
            ref=charpoly(L);assert p==ref
            C["characteristic_coefficients"]+=N+1
            out=-p[0] # det(B)=(-1)^(N-1)*(-1)^N p[0]
            assert out==det(B)
            return out
        W=extend(H,D,u,4*d)
        W=[[[center(x,q) for x in r] for r in G] for G in W]
        assert W==[sub(powers[k],xs,ys) for k in range(4*d)]
        C["recovered_signed_moment_cells"]+=4*d*m*m
        C["negative_moment_cells"]+=sum(x<0 for G in W for row in G for x in row)
        H=[sub(G,list(range(1,m,2)),list(range(0,m,2))) for G in W]
        C["nested_extracted_cells"]+=len(H)*(m//2)**2
        m//=2;d*=2

def permutation(rng,n):
    order=list(range(n)); rng.shuffle(order);P=zero(n)
    for i,j in enumerate(order):P[i][j]=1
    return P
def transpose(A):return list(map(list,zip(*A)))
def inv_unit_upper(M):
    n=len(M);W=eye(n)
    for j in range(n):
        for i in range(n-1,-1,-1):
            W[i][j]=(int(i==j)-sum(M[i][k]*W[k][j] for k in range(i+1,n)))
    assert mm(M,W)==eye(n)
    return W

def verify_massager(A,P,e,M):
    n=len(A)
    if sorted(sum(row) for row in P)!=[1]*n or sorted(sum(col) for col in zip(*P))!=[1]*n:return None
    if any(x not in (0,1) for row in P for x in row):return None
    if any(ei<0 for ei in e):return None
    for i in range(n):
        for j in range(n):
            if i==j and M[i][j]!=1:return None
            if i>j and M[i][j]!=0:return None
            if i<j and not(0<=M[i][j]<(1<<e[j])):return None
    W=mm(mm(A,P),M)
    if any(x%(1<<e[j]) for row in W for j,x in enumerate(row)):return None
    U=[[x>>e[j] for j,x in enumerate(row)] for row in W]
    if inv2(U) is None:return None
    assert det(A)==det(P)*(1<<sum(e))*det(U)
    C["verified_massager_cells"]+=n*n
    return U
def run(A,P,e,M):
    U=verify_massager(A,P,e,M)
    assert U is not None
    T=inv2(U);P2,sgn2=plu2(T)
    B=mm(U,P2);assert modmat(B,2)==eye(len(A))
    ans=det(P)*(1<<sum(e))*sgn2*core(B)
    assert ans==det(A)
    C["signed_determinant_fixtures"]+=1
    C["negative_determinants"]+=ans<0
    C["nonzero_2_valuations"]+=sum(e)>0

def sample_odd(rng,n,bits):
    while True:
        A=[[rng.randrange(-(1<<bits),1<<bits) for j in range(n)] for i in range(n)]
        if inv2(A) is not None:return A

def main():
    rng=random.Random(261126)
    # All literal 2x2 small odd matrices, plus explicit singular rejection.
    for row in itertools.product(range(-1,2),repeat=4):
        A=[list(row[:2]),list(row[2:])]; e=[0,0]
        if det(A)==0:
            assert verify_massager(A,eye(2),e,eye(2)) is None; C["singular_rejections"]+=1
        elif inv2(A) is not None:
            run(A,eye(2),e,eye(2))
    # Signed dense tests, nontrivial massagers, irregular dimensions and long inputs.
    for n,bits,reps in [(1,7,3),(3,5,5),(4,10,4),(5,12,3),(7,9,3),(8,10,3),
                        (9,6,2),(16,4,2),(3,96,2),(5,48,1)]:
        for z in range(reps):
            U=sample_odd(rng,n,bits)
            P=permutation(rng,n);e=[rng.randrange(0,5) for _ in range(n)]
            if z==0 and n>1:e[-1]+=bits
            M=eye(n)
            for i in range(n):
                for j in range(i+1,n):M[i][j]=rng.randrange(1<<e[j])
            S=zero(n)
            for i,ei in enumerate(e):S[i][i]=1<<ei
            A=mm(mm(mm(U,S),inv_unit_upper(M)),transpose(P))
            run(A,P,e,M)
            C["synthesized_nontrivial_massager_fixtures"]+=1
            if n>1:
                bad=[row[:] for row in A];bad[-1]=bad[0][:]
                assert verify_massager(bad,P,e,M) is None
                C["singular_rejections"]+=1
    # Independent polynomial convolution checks at varied precisions, including u=1.
    for m in [1,2,3,5]:
        for u in [1,2,7,19,63]:
            mod=1<<u
            A=[[[rng.randrange(-mod,mod) for _ in range(m)] for _ in range(m)] for _ in range(3)]
            B=[[[rng.randrange(-mod,mod) for _ in range(m)] for _ in range(m)] for _ in range(4)]
            W=packprod(A,B,u,6);ref=[zero(m) for _ in range(6)]
            for i,a in enumerate(A):
                for j,b in enumerate(B):ref[i+j]=madd(ref[i+j],mm(a,b,mod),mod)
            assert W==ref;C["independent_packed_convolution_cells"]+=6*m*m
    print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
if __name__=="__main__":main()
