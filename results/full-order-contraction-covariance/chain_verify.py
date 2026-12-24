from fractions import Fraction as F
from itertools import product,combinations
import random,json
rng=random.Random(968735)
def ident(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def zeros(n,m):return [[F(0) for _ in range(m)] for _ in range(n)]
def trn(A):return [list(x) for x in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def sm(A,B):return [[x+y for x,y in zip(u,v)] for u,v in zip(A,B)]
def sc(c,A):return [[c*x for x in u] for u in A]
def inv(A):
    n=len(A); aug=[list(r)+ident(n)[i] for i,r in enumerate(A)]
    for i in range(n):
        k=next(j for j in range(i,n) if aug[j][i])
        aug[i],aug[k]=aug[k],aug[i];v=aug[i][i];aug[i]=[x/v for x in aug[i]]
        for j in range(n):
            if j!=i:
                v=aug[j][i];aug[j]=[x-v*y for x,y in zip(aug[j],aug[i])]
    return [r[n:] for r in aug]
def trace(A):return sum(A[i][i] for i in range(len(A)))
def gram(A):return mm(A,trn(A))
def nf(A):return sum(x*x for row in A for x in row)
def diag(v):return [[x if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
def spans(I,i):return I[0]<=i<=I[1]
def hom(I,J):return I[0]<=J[0]<=I[1]<=J[1]
# Confirm exact interval compatibility including all boundary cases.
nhom=0
for L in range(1,8):
  ints=[(a,b) for a in range(L+1) for b in range(a,L+1)]
  for I,J in product(ints,repeat=2):
    ov=[i for i in range(L+1) if spans(I,i) and spans(J,i)]
    f=[F(i in ov) for i in range(L+1)]
    direct=bool(ov) and all(f[i-1]*(spans(I,i-1) and spans(I,i))==f[i]*(spans(J,i-1) and spans(J,i)) for i in range(1,L+1))
    assert direct==hom(I,J);nhom+=1
def coords(W,L):return [[j for j,I in enumerate(W) if spans(I,i)] for i in range(L+1)]
def wire_mats(W,L,values=None):
    C=coords(W,L); A=[]
    for i in range(1,L+1):
        m=zeros(len(C[i-1]),len(C[i]))
        for jj,j in enumerate(C[i]):
            if j in C[i-1]:
                m[C[i-1].index(j)][jj]=F(1) if values is None else values[i,j]
        A.append(m)
    return C,A
def chain(A):
    P=ident(len(A[0]))
    for M in A:P=mm(P,M)
    return P
def cov(A,a):
    n=len(A[0]);M=ident(n)
    for B,c in zip(A,a):
        M=sm(mm(mm(trn(B),M),B),sc(c*nf(B)*trace(M),ident(len(B[0]))))
    return trace(M)-nf(chain(A))
def subset(A,a,H):
    L=len(A);n=[len(A[0])]+[len(B[0]) for B in A]
    def h(s,t):
        P=ident(n[s])
        for B in A[s:t]:P=mm(P,B)
        return trace(mm(mm(mm(inv(H[s]),P),H[t]),trn(P)))
    z=F(0)
    for k in range(1,L+1):
        for J in combinations(range(1,L+1),k):
            w=h(0,J[0]-1)*h(J[-1],L)
            for i in J:w*=a[i-1]*h(i-1,i)
            for i,j in zip(J,J[1:]):w*=h(i,j-1)
            z+=w
    return z
def reduced(n,r,g,a):
    u=[F(0)]*r;v=F(0)
    for i,c in enumerate(a,1):
        ratios=[g[i][j]/g[i-1][j] for j in range(r)]
        t=c*sum(ratios)*((n[0] if i==1 else sum(g[i-1]))+sum(u)+(n[i-1]-r)*v)
        u=[x*d+t for x,d in zip(u,ratios)];v=t
    return sum(u)+(n[-1]-r)*v
nex=0;ncomm=0;nfams=0;nred=0;nlim=0;natt=0
for L in range(2,7):
 for trial in range(12):
    r=rng.randrange(0,4)
    W=[(0,L)]*r
    for _ in range(5):
        a0=rng.randrange(L+1);b0=rng.randrange(a0,L+1)
        if (a0,b0)!=(0,L):W.append((a0,b0))
    W.extend((i,i) for i in range(L+1)) # positive dimensions
    C,A=wire_mats(W,L);n=[len(x) for x in C]
    # Extend compatible endpoint flags by allowed scalar-on-overlap homs.
    entries={}
    for j,J in enumerate(W):
      for k,K in enumerate(W):
        if not hom(K,J):continue
        if J==K:
          entries[j,k]=F(j==k)
        elif (J[0]==K[0]==0 or J[1]==K[1]==L):
          entries[j,k]=F(rng.randrange(-2,3))
    X=[]
    for i in range(L+1):
        X.append([[entries.get((j,k),F(0)) for k in C[i]] for j in C[i]])
        assert mm(X[-1],inv(X[-1]))==ident(n[i])
    for i,B in enumerate(A,1):
        assert mm(X[i-1],B)==mm(B,X[i]);ncomm+=1
    assert mm(X[0],chain(A))==mm(chain(A),X[-1]);nex+=1
    a=[F(rng.randrange(1,4),100) for _ in range(L)]
    g=[[F(1)]*r]+[[F(rng.randrange(1,6),rng.randrange(1,4)) for j in range(r)] for i in range(L)]
    val={}
    for i in range(1,L+1):
        for j in C[i]:
            if j in C[i-1]:
                val[i,j]=g[i][j]/g[i-1][j] if j<r else F(1)
    # Use squares as actual weight for full wires so all data remain rational.
    gg=[[x*x for x in row] for row in g]
    def mats(eps):
        vp={key:(w if key[1]<r else eps) for key,w in val.items()}
        return wire_mats(W,L,vp)[1]
    F0=cov(mats(F(0)),a)
    assert F0==reduced(n,r,gg,a);nred+=1
    F1=cov(mats(F(1)),a);ep=F(1,3)
    Fe=cov(mats(ep),a)
    assert F0<=Fe<=F1 and Fe-F0<=ep**2*(F1-F0);nlim+=1
    extra=any(a0<b0 and (a0,b0)!=(0,L) for a0,b0 in W)
    if r:
        assert (F1>F0)==extra;natt+=1
    # Rational noncommuting midpoint under reflection of two distinct wires.
    if n[1]>=2 and trial<3 and L<=4:
        H=[ident(d) for d in n];H[1][0][0]=H[1][1][1]=F(5);H[1][0][1]=H[1][1][0]=F(3)
        Hr=[[list(row) for row in G] for G in H];Hr[1]=[list(row) for row in H[1]]
        Hr[1][0][1]=Hr[1][1][0]=F(-3)
        # Flip the same wire at every vertex: all other metrics are identity.
        Hm=[ident(d) for d in n];Hm[1][0][0]=Hm[1][1][1]=F(4)
        Fh=subset(A,a,H);Fr=subset(A,a,Hr);Fm=subset(A,a,Hm)
        assert Fh==Fr and Fm<=Fh;nfams+=1
nstat=0
for n,L in product(range(2,7),range(2,9)):
    de=F(1,n);a=F(1,25);sig=[F(1)]+[de**L]*(n-1)
    dims=[n]*(L+1)
    G=[[x**2 for x in sig]] # endpoint squared; interior prefix squared = sig
    g=[[F(1)]*n]+[sig]*(L-1)+G
    fs=reduced(dims,n,g,[a]*L)
    assert fs==sum(sig)**2/n*((1+n*n*a)**L-1)
    gd=[[F(1)]+[de**(2*i)]*(n-1) for i in range(L+1)]
    fd=reduced(dims,n,gd,[a]*L);q=1+(n-1)*de**2
    assert fd<=n*(1+a*q*n)**L
    nstat+=1
# Explicit rational orthogonal endpoint normal forms in nonorthogonal physical frames.
def ortho(n):
    U=ident(n)
    if n>=2: U[0][0]=U[1][1]=F(3,5);U[0][1]=F(4,5);U[1][0]=F(-4,5)
    assert gram(U)==ident(n)
    return U
def invertible(n):
    Q=ident(n)
    for i in range(n):
        Q[i][i]=F(rng.randrange(1,4))
        for j in range(i+1,n):Q[i][j]=F(rng.randrange(-2,3))
    return Q
northo=0
for L in range(2,7):
 for r in range(4):
    W=[(0,L)]*r+[(0,1),(0,L-1),(1,L),(L-1,L)]+[(i,i) for i in range(L+1)]
    C,A=wire_mats(W,L);n=[len(x) for x in C]
    ent={}
    for j,J in enumerate(W):
      for k,K in enumerate(W):
        if not hom(K,J):continue
        if J==K:ent[j,k]=F(j==k)
        elif (J[0]==K[0]==0 or J[1]==K[1]==L):ent[j,k]=F(rng.randrange(-2,3))
    X=[[[ent.get((j,k),F(0)) for k in C[i]] for j in C[i]] for i in range(L+1)]
    sig=[F(j+2) for j in range(r)]+[F(1)]*(n[0]-r)
    D=diag(sig);U=ortho(n[0]);V=ortho(n[L])
    Q=[mm(mm(U,D),inv(X[0]))]+[invertible(n[i]) for i in range(1,L)]+[mm(V,inv(X[-1]))]
    As=[mm(mm(Q[i-1],A[i-1]),inv(Q[i])) for i in range(1,L+1)]
    S=[U]+[mm(Q[i],X[i]) for i in range(1,L)]+[V]
    for i in range(1,L+1):
        actual=mm(mm(inv(S[i-1]),As[i-1]),S[i])
        assert actual==(mm(D,A[0]) if i==1 else A[i-1])
    assert chain(As)==mm(mm(mm(U,D),chain(A)),trn(V))
    northo+=1
print(json.dumps(dict(orthogonal_endpoint_frames=northo,interval_hom_boundaries=nhom,endpoint_extensions=nex,arrow_commutations=ncomm,exact_sign_midpoints=nfams,reduced_covariances=nred,dead_wire_tolerances=nlim,strict_attainment_fixtures=natt,stationary_distributed=nstat),sort_keys=True,indent=2))
