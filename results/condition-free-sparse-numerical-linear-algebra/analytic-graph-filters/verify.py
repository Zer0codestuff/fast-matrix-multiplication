from fractions import Fraction as F
import itertools, json, math, random
count={}
def inc(s,n=1):count[s]=count.get(s,0)+n
def P2(e): return F(2**e) if e>=0 else F(1,2**(-e))
def sqrtpow(x):
    assert x>0
    a,b=math.isqrt(x.numerator),math.isqrt(x.denominator)
    assert a*a==x.numerator and b*b==x.denominator
    return F(a,b)
def zeros(m,n):return [[F(0) for _ in range(n)] for _ in range(m)]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[v[i] if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def trans(A):return list(map(list,zip(*A)))
def mul(A,B):
    return [[sum((a*b for a,b in zip(row,col)),F(0)) for col in zip(*B)] for row in A]
def scale(v,A):return [[v*x for x in row] for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def inv(A):
    n=len(A); a=[list(r)+list(e) for r,e in zip(A,eye(n))]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j])
        a[j],a[k]=a[k],a[j]; d=a[j][j];a[j]=[x/d for x in a[j]]
        for i in range(n):
            if i!=j:
                d=a[i][j];a[i]=[x-d*y for x,y in zip(a[i],a[j])]
    return [r[n:] for r in a]
def solve(A,y):return [r[0] for r in mul(inv(A),[[v] for v in y])]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def mv(A,x):return [dot(r,x) for r in A]
def lap(n,edges):
    L=zeros(n,n)
    for u,v,w in edges: # ground = n
        if u<n:L[u][u]+=w
        if v<n:L[v][v]+=w
        if u<n and v<n:L[u][v]-=w;L[v][u]-=w
    return L
def tree_path(T,n,u,v):
    adj=[[] for _ in range(n+1)]
    for j,(a,b,w) in enumerate(T):adj[a].append((b,j,1));adj[b].append((a,j,-1))
    stack=[(u,-1,[])]
    while stack:
        x,parent,path=stack.pop()
        if x==v:return path
        for y,j,s in adj[x]:
            if y!=parent:stack.append((y,x,path+[(j,s)]))
    raise AssertionError
def max_tree(n, edges):
    p=list(range(n+1))
    def root(i):
        while p[i]!=i:i=p[i]
        return i
    out=[]
    for u,v,w in sorted(edges,key=lambda e:(-e[2],e[0],e[1])):
        x,y=root(u),root(v)
        if x!=y:p[x]=y;out.append((u,v,w))
    assert len(out)==n
    return out
rng=random.Random(1914)
for case in range(50):
    n=2 if case<18 else rng.randrange(3,6)
    pairs=list(itertools.combinations(range(n+1),2))
    E=[(u,v,P2(2*rng.randrange(-12,13))) for u,v in pairs if v==u+1 or rng.randrange(2)]
    T=max_tree(n,E)
    paths={uv:tree_path(T,n,*uv) for uv in pairs}
    c={uv:min(T[j][2] for j,s in p) for uv,p in paths.items()}
    avec={}
    for uv,p in paths.items():
        a=[F(0)]*n
        for j,s in p:a[j]=s*sqrtpow(c[uv]/T[j][2])
        assert all(abs(v)<=1 for v in a)
        avec[uv]=a
        inc("forest_path_cells",n)
    true={uv:F(0) for uv in pairs}
    for u,v,w in E:true[u,v]+=w
    # Extra edges on pairs are deliberately absent from one sample.
    for uv in pairs:
        if not true[uv] and rng.randrange(3)==0:true[uv]=c[uv]/(16*n*n)
    d=[true[uv]/c[uv] for uv in pairs]
    assert all(0<=v<=n*n for v in d)
    N=zeros(n,n)
    for val,uv in zip(d,pairs):
        a=avec[uv]
        for i in range(n):
            for j in range(n):N[i][j]+=val*a[i]*a[j]
    # Check exact coordinate energy identity (signed path signs included).
    x=[F(rng.randrange(-7,8)) for _ in range(n)]+[F(0)]
    z=[sqrtpow(w)*(x[u]-x[v]) for u,v,w in T]
    assert dot(z,mv(N,z))==sum(true[u,v]*(x[u]-x[v])**2 for u,v in pairs)
    inc("normalized_energy")
    eta=F(1,256)
    # T_hat=2(1+eta)S-(1-eta)S.
    H=scale(1+3*eta,N)
    bound=F(3)*eta*max(F(1),sum(d))
    assert all(abs(H[i][j]-N[i][j])<=bound for i in range(n) for j in range(n))
    if n==2:
        # Exact tiny rational LP vertex enumeration (not complexity proof).
        m=len(pairs); inequalities=[]
        for l in range(m):
            r=[F(j==l) for j in range(m)]
            inequalities.append((r,F(n*n+2))); inequalities.append(([-v for v in r],F(0)))
        for i in range(n):
            for j in range(i,n):
                r=[avec[uv][i]*avec[uv][j] for uv in pairs]
                inequalities.append((r,H[i][j]+bound))
                inequalities.append(([-v for v in r],-H[i][j]+bound))
        assert all(dot(r,d)<=b for r,b in inequalities)
        recovered=None
        for active in itertools.combinations(inequalities,m):
            try:y=solve([r for r,b in active],[b for r,b in active])
            except StopIteration:continue
            if all(dot(r,y)<=b for r,b in inequalities):
                recovered=y;break
        assert recovered is not None
        R=zeros(n,n)
        for val,uv in zip(recovered,pairs):
            assert val>=0
            a=avec[uv]
            for i in range(n):
                for j in range(n):R[i][j]+=val*a[i]*a[j]
        assert all(abs(R[i][j]-N[i][j])<=2*bound for i in range(n) for j in range(n))
        inc("actual_nonnegative_lp_recoveries")

# Exact complex rational operations and polynomial coefficients.
cz=(F(0),F(0));one=(F(1),F(0));e=(F(3,5),F(4,5))
def ca(x,y):return (x[0]+y[0],x[1]+y[1])
def cs(x,c):return (x[0]*c,x[1]*c)
def cm(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def cj(x):return (x[0],-x[1])
def cn2(x):return x[0]*x[0]+x[1]*x[1]
def cd(x,y):return cs(cm(x,cj(y)),1/cn2(y))
def sub(x,y):return ca(x,cs(y,-1))
def padd(a,b):
    return [ca(a[i] if i<len(a) else cz,b[i] if i<len(b) else cz) for i in range(max(len(a),len(b)))]
def pmul(a,b):
    c=[cz]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=ca(c[i+j],cm(x,y))
    return c
def peval(A,p):
    z=cz
    for v in reversed(A):z=ca(cs(z,p),v)
    return z
def qpoly(h):
    E=[cz,cs(e,-1),cm(e,ca(one,cj(e)))]
    U=[cz,(F(16,5),F(0)),(F(-16,5),F(0))]
    poly=[one]; v=[one]
    for _ in range(h):v=pmul(v,U);poly=padd(poly,v)
    return pmul(E,poly)
def qtrue(p):return cd(cs(e,p),sub(cs(ca(one,e),p),one))
for h in (4,8,12):
    Q=qpoly(h); D=len(Q)-1; assert Q[0]==cz and D==2*h+2
    ell1=sum(abs(v[0])+abs(v[1]) for v in Q)
    delta=P2(-120)
    t=[1+(j+1)*delta for j in range(D)]
    A=[[F(0)]*D for _ in range(D)]
    for k in range(1,D+1):
        for i in range(k):
            a=F(1)
            for j in range(k):
                if j!=i:a*=t[j]/(t[j]-t[i])
            A[k-1][i]=a
        assert sum(A[k-1])==1
    B=[cz]*D
    for k in range(1,D+1):
        for i in range(k):B[i]=ca(B[i],cs(Q[k],A[k-1][i]))
    assert max(max(x.numerator.bit_length(),x.denominator.bit_length()) for v in B for x in v)<120*D*4
    for lam in [F(0),F(1,11),F(1),F(3,7),F(11,3)]+[P2(j) for j in (-160,-60,-20,20,60,160)]:
        p=1/(1+lam); den=sub(cs(ca(one,e),p),one); d=cn2(den)
        assert F(1,5)<=d<=1
        exact=qtrue(p)
        poly=peval(Q,p)
        assert poly==cs(exact,1-(1-d)**(h+1))
        assert cn2(sub(exact,poly))<=(5*p*(F(4,5))**(h+1))**2
        inc("exact_complex_kernel_truncations")
        prod=F(1);actual=cz
        for k in range(1,D+1):
            prod*=t[k-1]/(lam+t[k-1])
            val=sum((A[k-1][i]*t[i]/(lam+t[i]) for i in range(k)),F(0))
            assert val==prod
            assert 0<=prod-p**k<=2*D*D*delta*p
            actual=ca(actual,cs(Q[k],prod))
            inc("literal_real_resolvent_partial_fractions")
        collapsed=cz
        for i,b in enumerate(B):collapsed=ca(collapsed,cs(b,t[i]/(lam+t[i])))
        assert collapsed==actual
        assert cn2(sub(actual,poly))<=(2*ell1*D*D*delta*p)**2
        inc("collapsed_signed_shift_formulas")

# Nonmonotone f, two-sided scalar power-growth and two positive envelopes.
# x=4^j, so sqrt(x) is exact.
def fun(j):
    x=P2(2*j);z=x**8
    return P2(j)*(2+4*z/(1+z)**2)
assert F(1,2)*(2+F(4*3,16))+F(8*4*3*(1-3),64)<0
inc("nonmonotone_exact_derivative")
for center in (-50,-20,0,20,50):
    lam=P2(2*center);f=fun(center);g=1/f
    totalF=F(0);totalG=F(0)
    for j in range(center-24,center+25):
        t=P2(2*j);ff=fun(j);gg=1/ff
        normF=ff/f*lam/(lam+t);normG=gg/g*t/(lam+t)
        bound=F(3,2)*P2(-abs(j-center))
        assert 0<normF<=bound and 0<normG<=bound
        totalF+=normF;totalG+=normG
        inc("two_positive_envelope_tail_terms")
    assert F(1,2)<=totalF<=F(9,2) and F(1,2)<=totalG<=F(9,2)
    inc("two_sided_envelope_instances")

# Actual small shifted graph query with severe mass separation, exact dual readout.
for gap in (12,40,80):
    n=3
    mass=[P2(-gap),F(1),P2(gap)]
    # even gaps; individual D and G scales exact
    w=[P2(gap),F(1),P2(-gap)]
    edges=[(0,1,w[0]),(1,2,w[1]),(2,3,w[2]),(0,2,F(1,2))]
    L=lap(n,edges);M=diag(mass)
    B=[[F(1),F(0),F(0)],[F(-1),F(1),F(0)],[F(0),F(-1),F(1)]]
    D=diag([sqrtpow(x) for x in mass])
    Dinv=diag([1/sqrtpow(x) for x in mass])
    H=mul(Dinv,mul(L,Dinv));V=mul(Dinv,mul(B,D))
    s=[w[i]/mass[i] for i in range(n)]
    G=[1/sqrtpow(x) for x in s]
    Ghalf=diag([1/sqrtpow(x) for x in G])
    R=mul(B,mul(D,Ghalf))
    for c in s:
        gc=1/sqrtpow(c)
        p=mul(scale(c,inv(add(H,scale(c,eye(n))))),eye(n))
        t=[c*(1+(i+1)*P2(-60)) for i in range(5)]
        rshift=[scale(v,inv(add(H,scale(v,eye(n))))) for v in t]
        prod=eye(n)
        for k in range(1,6):
            prod=mul(prod,rshift[k-1])
            ans=zeros(n,n)
            for i in range(k):
                a=F(1)
                for j in range(k):
                    if i!=j:a*=t[j]/(t[j]-t[i])
                ans=add(ans,scale(a,rshift[i]))
            assert ans==prod
            inc("matrix_shift_product_cell",n*n)
        for t0 in t:
            z=[F(2),F(-1),F(3,2)]
            # Explicit source (individual terms prior to a vertex sum).
            rr=diag([sqrtpow(gc/x) for x in G])
            bprime=mv(mul(B,mul(D,rr)),z)
            y=solve(add(L,scale(t0,M)),bprime)
            read=mv(scale(c,mul(D,trans(B))),y)
            got=mv(scale(t0/c,rr),read)
            direct=mv(scale(gc,mul(trans(R),mul(scale(t0,inv(add(L,scale(t0,M)))),R))),z)
            assert got==direct
            inc("actual_sparse_dipole_scaled_readout",n)
print(json.dumps(count,sort_keys=True,indent=2))
