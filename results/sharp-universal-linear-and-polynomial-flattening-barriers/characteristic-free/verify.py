from itertools import product, combinations
from math import comb, prod
from fractions import Fraction
import random,json

rng=random.Random(58291228)
counts={}
def add(k,n=1): counts[k]=counts.get(k,0)+n
def zr(m,n): return [[0]*n for _ in range(m)]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def transpose(A): return [list(r) for r in zip(*A)] if A else []
def hcat(A,B): return [a+b for a,b in zip(A,B)]
def vcat(A,B): return A+B
def mul(A,B,p):
    return [[sum(a*b for a,b in zip(r,c))%p for c in zip(*B)] for r in A]
def rank(A,p):
    if not A or not A[0]: return 0
    M=[[v%p for v in r] for r in A]; n=len(M[0]); r=0
    for j in range(n):
        k=next((k for k in range(r,len(M)) if M[k][j]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; v=pow(M[r][j],-1,p)
        M[r]=[v*x%p for x in M[r]]
        for k in range(r+1,len(M)):
            z=M[k][j]
            if z: M[k]=[(x-z*y)%p for x,y in zip(M[k],M[r])]
        r+=1
        if r==len(M): break
    return r
def colbasis(A,p):
    if not A: return A
    B=zr(len(A),0); r=0
    for c in zip(*A):
        C=hcat(B,[[x] for x in c]); s=rank(C,p)
        if s>r:B=C;r=s
    return B
def rowbasis(A,p,n=None):
    if not A:return []
    return transpose(colbasis(transpose(A),p))
def bdiag(Bs):
    m=sum(len(B) for B in Bs); n=sum(len(B[0]) for B in Bs)
    M=zr(m,n); i=j=0
    for B in Bs:
        for u,r in enumerate(B): M[i+u][j:j+len(r)]=r
        i+=len(B); j+=len(B[0])
    return M
def outer(u,v,p):return [[a*b%p for b in v] for a in u]
def kron(A,B,p):
    return [[A[i][j]*B[u][v]%p for j in range(len(A[0])) for v in range(len(B[0]))] for i in range(len(A)) for u in range(len(B))]
def basis_matrix(n,p):
    A=eye(n)
    for it in range(n*2):
        i,j=rng.sample(range(n),2); z=rng.randrange(p)
        A[i]=[(a+z*b)%p for a,b in zip(A[i],A[j])]
    return A
def normalize(Ms,p):
    M=[r[:] for r in Ms[0]]; m=len(M); n=len(M[0]); L=eye(m); R=eye(n)
    r=0
    while r<min(m,n):
        ij=next(((i,j) for i in range(r,m) for j in range(r,n) if M[i][j]%p),None)
        if ij is None: break
        i,j=ij; M[r],M[i]=M[i],M[r]; L[r],L[i]=L[i],L[r]
        for A in (M,R):
            for row in A: row[r],row[j]=row[j],row[r]
        z=pow(M[r][r]%p,-1,p)
        for A in (M,L): A[r]=[x*z%p for x in A[r]]
        for i in range(m):
            if i==r: continue
            z=M[i][r]
            for A in (M,L): A[i]=[(a-z*b)%p for a,b in zip(A[i],A[r])]
        for j in range(n):
            if j==r:continue
            z=M[r][j]
            for A in (M,R):
                for row in A: row[j]=(row[j]-z*row[r])%p
        r+=1
    assert M==[[int(i==j and i<r) for j in range(n)] for i in range(m)]
    return [mul(mul(L,A,p),R,p) for A in Ms],r
def subsets(d): return [frozenset(i for i in range(d) if mask>>i&1) for mask in range(1<<d)]
def family(dims,t=Fraction(1)):
    d=len(dims); ss=subsets(d); universe=frozenset(range(d))
    weights=[Fraction(n-1)/t for n in dims]
    assert all(w>=1 for w in weights)
    # Exact tie-break additive mask sum; monotone factors with positive tie weights.
    def k(S):return (prod(weights[i] for i in S),sum(1<<i for i in S))
    F=[S for S in ss if S and k(S)<k(universe-S)]
    Fset=set(F)
    assert all(S in Fset or universe-S in Fset for S in ss if S and S!=universe)
    assert all(not U or U in Fset for S in F for U in ss if U<=S)
    assert all(U in Fset or V in Fset for U in ss for V in ss if U and V and not U&V)
    assert sum(prod(weights[i] for i in S) for S in F)==sum(min(k(S)[0],k(universe-S)[0]) for S in ss)/2-1
    add('complement_guards',len(ss)**2)
    return Fset
def annih(U,V,D,p):
    m=len(D); n=len(D[0]); q=len(V); r=len(U[0]) if U else 0
    # r,s are actual basis sizes.
    A=hcat(D,U)+hcat(V,zr(q,r))
    return rank(A,p)==r+q
def checks_module(dims,p,with_koszul):
    d=len(dims); inds=list(product(*[range(n) for n in dims]))
    # Every block is a pure rank-one splitting of axes, OR exterior x rank2 * split other axes.
    blocks=[]; r0=0
    for z in range(2):
        S=frozenset(i for i in range(d) if rng.randrange(2)); T=frozenset(range(d))-S
        ur=3; vc=3
        def tab(Q,n):
            vals=list(product(*[range(dims[i]) for i in sorted(Q)]))
            D={a:[rng.randrange(p) for _ in range(n)] for a in vals}
            D[tuple(0 for _ in Q)]=[1]+[0]*(n-1)
            return D
        U=tab(S,ur); V=tab(T,vc)
        blocks.append([outer(U[tuple(a[i] for i in sorted(S))],V[tuple(a[i] for i in sorted(T))],p) for a in inds]);r0+=1
    if with_koszul:
        assert dims[0]==3
        S=frozenset(i for i in range(1,d) if i%2); T=frozenset(range(1,d))-S
        U=tab(S,2); V=tab(T,2)
        def skew(i):
            x=[int(j==i) for j in range(3)]
            return [[0,x[2],-x[1]],[-x[2],0,x[0]],[x[1],-x[0],0]]
        blocks.append([kron(skew(a[0]),outer(U[tuple(a[i] for i in sorted(S))],V[tuple(a[i] for i in sorted(T))],p),p) for a in inds]);r0+=2
    Ms=[bdiag([B[i] for B in blocks]) for i in range(len(inds))]
    L=basis_matrix(len(Ms[0]),p); R=basis_matrix(len(Ms[0][0]),p)
    Ms=[mul(mul(L,M,p),R,p) for M in Ms]; Ms,rho=normalize(Ms,p); assert rho==r0
    Mc=dict(zip(inds,Ms)); m=len(Ms[0])-rho; n=len(Ms[0][0])-rho
    assert m>0 and n>0
    # Also test pure values against cap on trace of random assignments.
    for _ in range(5):
        xs=[[rng.randrange(p) for _ in range(k)] for k in dims]
        Y=zr(m+rho,n+rho)
        for a,M in Mc.items():
            w=prod(xs[i][a[i]] for i in range(d))%p
            if w:Y=[[(x+w*y)%p for x,y in zip(rr,ss)] for rr,ss in zip(Y,M)]
        assert rank(Y,p)<=rho; add('literal_pure_caps')
    F=family(dims)
    # Additional valid family by cardinality for even d; order all selected coefficients.
    U=zr(m,0); V=[]; charge=0
    order=sorted([a for a in inds if frozenset(i for i,x in enumerate(a) if x) in F],key=lambda a:(sum(x!=0 for x in a),a))
    for a in order:
        M=Mc[a]; B=[r[rho:] for r in M[:rho]]; C=[r[:rho] for r in M[rho:]]; D=[r[rho:] for r in M[rho:]]
        assert annih(U,V,D,p)
        old=len(U[0])+len(V)
        U=colbasis(hcat(U,C),p); V=rowbasis(V+B,p)
        incr=len(U[0])+len(V)-old
        assert 0<=incr<=rank(M,p)<=rho
        charge+=rank(M,p)
        add('paired_charges')
    assert len(U[0])+len(V)<=charge
    for M in Ms:
        D=[r[rho:] for r in M[rho:]]
        assert annih(U,V,D,p)
        add('full_cover_coefficients')
    for _ in range(5):
        Y=zr(m+rho,n+rho)
        for M in Ms:
            w=rng.randrange(p)
            if w:Y=[[(x+w*y)%p for x,y in zip(rr,ss)] for rr,ss in zip(Y,M)]
        assert rank(Y,p)<=2*rho+len(U[0])+len(V)<=rho*(2+sum(prod(dims[i]-1 for i in S) for S in F))
        add('arbitrary_tensor_rank_covers')
    add('modular_models')
def hassemult(poly,a,p):
    D=max(sum(e) for e in poly)
    d=len(a)
    for order in range(D+1):
        for v in product(range(order+1),repeat=d):
            if sum(v)!=order:continue
            c=0
            for e,h in poly.items():
                if any(i>j for i,j in zip(v,e)):continue
                c+=h*prod(comb(j,i)*pow(x,j-i,p) for i,j,x in zip(v,e,a))
            if c%p:return order
    raise AssertionError('zero polynomial')
for p in (2,3,5,7):
    for dims in ((2,2),(3,2,2),(3,3,3),(3,2,2,2),(2,2,2,2,2),(3,2,2,2,2)):
        for t in range(2):checks_module(dims,p,dims[0]==3 and t==1)
    for v in range(1,4):
        for degree in (1,2,4,6):
            ex=[e for e in product(range(degree+1),repeat=v) if sum(e)<=degree]
            for _ in range(4):
                poly={e:rng.randrange(p) for e in ex}
                poly={k:x for k,x in poly.items() if x}
                if not poly:poly={tuple(0 for _ in range(v)):1}
                D=max(sum(e) for e in poly); acc=0
                for a in product(range(p),repeat=v):
                    acc+=hassemult(poly,a,p); add('hasse_point_multiplicities')
                assert p*acc<=D*p**v
    # Genuinely small-field rank deficit: diagonal nonzero affine forms.
    for variables in (1,2,3):
        fs=list(product(range(p),repeat=variables+1))
        fs=[f for f in fs if any(f)]
        for trial in range(6):
            forms=rng.choices(fs,k=12)
            total=0
            for a in product(range(p),repeat=variables):
                vals=[(f[0]+sum(x*y for x,y in zip(f[1:],a)))%p for f in forms]
                r=sum(x!=0 for x in vals)
                # rank of diagonal matrix; symbolic rank=12 (every factor nonzero)
                assert rank([[vals[i] if i==j else 0 for j in range(12)] for i in range(12)],p)==r
                total+=r;add('pointwise_rank_specializations')
            assert p*total>=(p-1)*len(forms)*p**variables
for d in range(2,8):
    for n in (2,3,4,8):
        F=family((n,)*d)
        m=d//2;k=n-1
        actual=2+sum(k**len(S) for S in F)
        expected=1+sum(comb(d,j)*k**j for j in range(m+1 if d%2 else m))
        if not d%2:expected+=comb(d,m)*k**m//2
        assert actual==expected;add('exact_parity_formulas')
    for _ in range(8):
        dims=tuple(rng.randrange(2,16) for i in range(d)); family(dims)
        dims=tuple(rng.randrange(3,16) for i in range(d))
        family(dims,Fraction(2))
        add('weighted_aspects')
print(json.dumps(counts,sort_keys=True,indent=2))
