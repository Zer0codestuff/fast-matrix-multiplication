from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
from pathlib import Path
import random,json
rng=random.Random(408);Z=Counter()
p=0
def c(x):return x%p if p else Fraction(x)
def inv(x):return pow(x,-1,p) if p else 1/Fraction(x)
def mm(A,B):
    return [[c(sum(x*y for x,y in zip(r,s)))for s in zip(*B)] for r in A]
def eye(n):return [[int(i==j) for j in range(n)]for i in range(n)]
def transpose(A):return list(map(list,zip(*A)))
def rank_ker(A,n):
    A=[[c(x) for x in r]for r in A];P=[];k=0
    for j in range(n):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i]
        z=inv(A[k][j]);A[k]=[c(z*x)for x in A[k]]
        for i in range(len(A)):
            if i!=k and A[i][j]:
                z=A[i][j];A[i]=[c(x-z*y)for x,y in zip(A[i],A[k])]
        P.append(j);k+=1
        if k==len(A):break
    W=[]
    for j in range(n):
        if j in P:continue
        w=[c(0)]*n;w[j]=c(1)
        for i,k in enumerate(P):w[k]=c(-A[i][j])
        W.append(w)
    return len(P),W
def inverse(A):
    n=len(A);B=[[c(x) for x in r]+t for r,t in zip(A,eye(n))]
    for j in range(n):
        i=next((i for i in range(j,n) if B[i][j]),None)
        if i is None:return
        B[i],B[j]=B[j],B[i];b=inv(B[j][j]);B[j]=[c(b*x)for x in B[j]]
        for i in range(n):
            if i==j:continue
            u=B[i][j];B[i]=[c(x-u*y)for x,y in zip(B[i],B[j])]
    return [r[n:] for r in B]
def gram(A):
    n=len(A);M=[r.copy() for r in A];R=[];W=[]
    while True:
        j=next((j for j in range(n) if M[j][j]),None)
        if j is not None:
            v=[M[i][j] for i in range(n)];l=inv(v[j])
        elif p!=2 and any(any(r) for r in M):
            a,b=next((i,j)for i,j in product(range(n),repeat=2)if M[i][j])
            v=[c(M[i][a]+M[i][b])for i in range(n)]
            l=inv(c(2*M[a][b]))
        else:
            break
        R.append((l,v))
        M=[[c(a-l*v[i]*v[j])for j,a in enumerate(r)]for i,r in enumerate(M)]
    if not any(any(r) for r in M):return R
    assert p==2
    if R:
        l,v=R.pop();assert l==1;W=[v]
    else:
        v=[c(0)]*n;W=[v]
    while True:
        e=next(((i,j)for i,j in product(range(n),repeat=2)if M[i][j]),None)
        if e is None:break
        a,b=e;z=inv(M[a][b]);a,b=([r[a]for r in M],[c(z*r[b])for r in M])
        M=[[c(x-a[i]*b[j]-b[i]*a[j])for j,x in enumerate(r)]for i,r in enumerate(M)]
        v=W.pop()
        W.extend([[c(x+y)for x,y in zip(v,a)],[c(x+y)for x,y in zip(v,b)],[c(x+y+z)for x,y,z in zip(v,a,b)]])
        Z['alternating_pivots']+=1
    return R+[(c(1),v)for v in W]

def random_sym(n,alt=False):
    A=[[c(0) for _ in range(n)]for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            A[i][j]=A[j][i]=0 if alt and i==j else c(rng.randrange(-4,5))
    return A
def tape(A,D):
    n=len(A); M=[[c(a-(D[i] if i==j else 0))for j,a in enumerate(r)]for i,r in enumerate(A)]
    G=gram(M);b,_=rank_ker(M,n)
    assert len(G)<=b+(p==2)
    assert all(c(sum(l*v[i]*v[j]for l,v in G))==M[i][j]for i,j in product(range(n),repeat=2))
    E=eye(n+1);z=E[n]
    # w accounts for two-z coefficients already introduced by the n cubes.
    W=[c(-d*d)for d in D]+[0]; h=c(1-sum(d**3 for d in D))
    L=c(sum(l for l,v in G));V=[c(sum(l*v[i]for l,v in G))for i in range(n)]+[0]
    terms=[({0:1},{0:r[:n]+[D[i]]})for i,r in enumerate(E[:-1])]
    terms.extend(({-2:l},{0:z,1:v+[0]})for l,v in G)
    if p==2 and b and all(M[i][i]==0 for i in range(n)):
        assert L==1 and not any(V)
        terms.append(({-2:c(-L),0:h},{0:z,2:[c(-a*inv(L))for a in W]}))
        Z['alternating_one_anchor_tapes']+=1
    else:
        terms.extend([({-3:-1},{0:z,2:V,3:[c(-a)for a in W]}),
                      ({-3:1,-2:c(-L),0:h},{0:z})])
    assert len(terms)<=n+b+2
    S=defaultdict(lambda:defaultdict(int))
    for L,B in terms:
        for i,j,k in product(range(n+1),repeat=3):
            for (a,u),(b,v),(q,w)in product(B.items(),repeat=3):
                if not u[i] or not v[j] or not w[k]:continue
                for d,l in L.items():add_pol(S[i,j,k],a+b+q+d,l*u[i]*v[j]*w[k])
    for i,j,k in product(range(n+1),repeat=3):
        q=int(i==j==k)
        if sum(a==n for a in (i,j,k))==1:
            a,b=(a for a in (i,j,k) if a<n);q+=A[a][b]
        assert {k:x for k,x in S[i,j,k].items() if k<=0}==({0:c(q)} if c(q) else {})
        Z['literal_cubic_coefficients_verified']+=1
    Z['symmetric_upper_tapes']+=1
def add_pol(R,i,u):
    v=c(R.get(i,0)+u)
    if v:R[i]=v
    else:R.pop(i,None)

def deleted_case(k,d):
    S=random_sym(k);Q=random_sym(d)
    R=[[c(rng.randrange(-2,3))for j in range(d)]for i in range(k)]
    # Independently check the series for H^-1 through exponent 5.
    I=eye(d);series={1:I}
    for j in range(2,6):series[j]=[list(map(lambda x:c(-x),r))for r in mm(Q,series[j-1])]
    assert series[1]==I
    for j in range(1,5):
        tree=mm(Q,series[j])
        assert all(c(series[j+1][a][b]+tree[a][b])==0 for a,b in product(range(d),repeat=2))
        Z['positive_t_deleted_schur_series_checks']+=1
    # Finite specialization of the same identity, and upper tape of the perturbed family.
    for u in range(1,(p or 7)):
        H=[[c(q+(u if i==j else 0))for j,q in enumerate(r)]for i,r in enumerate(Q)]
        B=inverse(H)
        if B is None:continue
        V=mm(mm(R,B),transpose(R))
        X=[[c(a+V[i][j])for j,a in enumerate(row)]+R[i] for i,row in enumerate(S)] + [r+row for r,row in zip(transpose(R),Q)]
        D=[c(rng.randrange(-3,4))for _ in range(k)]+[c(-u)]*d
        M=[[c(a-(D[i] if i==j else 0))for j,a in enumerate(r)]for i,r in enumerate(X)]
        K=[[c(a-(D[i] if i==j else 0))for j,a in enumerate(r)]for i,r in enumerate(S)]
        assert rank_ker(M,k+d)[0]==d+rank_ker(K,k)[0]
        if k+d<7:tape(X,D)
        Z['full_meromorphic_pivot_specializations']+=1
        return

def common_plane(n,k):
    q=n+k
    C=eye(n)+[[c(rng.randrange(-4,5))for _ in range(n)]for _ in range(k)]
    P=[[int(i==j) for j in range(q)]for i in range(n)]
    # Optional independent normalization P C = I while using transverse rows.
    for i in range(n):
        for h in range(k):
            a=c(rng.randrange(-4,5));P[i][n+h]=a
            for j in range(n):P[i][j]=c(P[i][j]-a*C[n+h][j])
    assert mm(P,C)==eye(n)
    CP=mm(C,P)
    J=[[c(int(i==j)-x)for j,x in enumerate(r)]for i,r in enumerate(CP)]
    Q=[[c(rng.randrange(-4,5))for _ in range(q)]for _ in range(n)]
    last=[c(rng.randrange(-4,5))for _ in range(q)]
    def d(x):return [c(sum(x[i]*Q[i][j]for i in range(n)))for j in range(q)]
    def D(X,v):return [[c(x*y)for x,y in zip(r,v)]for r in X]
    F=[mm(D([last],d(x)),J)[0] for x in eye(n)]
    _,S=rank_ker(transpose(F),n);assert len(S)>=n-k
    for x,y in product(S,repeat=2):
        X,Y=d(x),d(y)
        wX=mm(D([last],X),C);wY=mm(D([last],Y),C)
        MX=mm(D(P,X),C);MY=mm(D(P,Y),C)
        assert mm(wX,MY)==mm(wY,MX)
        Z['pairwise_common_plane_identities']+=1
    Z['normalized_common_plane_fixtures']+=1

for p in (0,2,3,5,7,11):
    for j in range(24):
        n=rng.randrange(1,7);A=random_sym(n,alt=(p==2 and j%2==0))
        D=[c(0 if p==2 and j%2==0 else rng.randrange(-3,4))for _ in range(n)]
        tape(A,D)
        common_plane(n,rng.randrange(n))
    for j in range(12):deleted_case(rng.randrange(1,4),rng.randrange(1,4))
out={'status':'PASS',**Z}
print(json.dumps(out,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')

