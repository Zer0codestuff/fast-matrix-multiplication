"""Exact controls for rank-one components, the equality code, and small-field gaps."""
from itertools import chain,combinations,combinations_with_replacement,product
import json,random,math
Q=101
def modred(A,p,n=None):
    a=[[x%p for x in r] for r in A];n=n or len(a[0]);j=0;pv=[]
    for i in range(n):
        k=next((k for k in range(j,len(a)) if a[k][i]),None)
        if k is None:continue
        a[k],a[j]=a[j],a[k];z=pow(a[j][i],-1,p);a[j]=[z*x%p for x in a[j]]
        for k,r in enumerate(a):
            if k!=j and (z:=r[i]):a[k]=[(x-z*y)%p for x,y in zip(r,a[j])]
        pv.append(i);j+=1
        if j==len(a):break
    return tuple(tuple(r) for r in a[:j]),pv
def null(A,p):
    n=len(A[0]);a,pv=modred(A,p)
    B=[]
    for j in range(n):
        if j in pv:continue
        r=[0]*n;r[j]=1
        for w,i in enumerate(pv):r[i]=-a[w][j]%p
        B.append(r)
    return B
def prod(a,b,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*b)] for row in a]
def eq(a,b,p):return modred(a,p)[0]==modred(b,p)[0]
def norm_pair(w,p):
    q=next(x for x in w if x);v=pow(q,-1,p)
    return tuple(x*v%p for x in w)
def hide(V,p,seed):
    r=random.Random(seed);d=len(V)
    while True:
        m=[[r.randrange(p) for j in range(d)] for i in range(d)]
        if len(modred(m,p)[0])==d:return prod(m,V,p)
def gweights(nodes,p):
    return [pow(math.prod(x-y for y in nodes if y!=x)%p,-1,p) for x in nodes]
def equality_control(a,b,f,p):
    N=a+b+2*f-1
    r=random.Random(652023+a+b+f);z=r.sample(range(p),N);w=gweights(z,p)
    u=[r.randrange(1,p) for j in z];v=[r.randrange(1,p) for j in z]
    A=hide([[v[j]*pow(x,i,p)%p for j,x in enumerate(z)] for i in range(a)],p,11)
    B=hide([[u[j]*pow(x,i,p)%p for j,x in enumerate(z)] for i in range(b)],p,31)
    C=[[a_i*b_i%p for a_i,b_i in zip(x,y)] for x,y in product(A,B)]
    K=null(C,p);assert len(K)==2*f
    # Undo unknown coordinate scalings: the known weight lifts are only used
    # to obtain a two-row Krylov witness in this independently basis-hidden input.
    def check_subset(idx):
        g=gweights([z[j] for j in idx],p)
        d0=[g[i]*pow(v[j]*u[j]%p,-1,p)%p for i,j in enumerate(idx)]
        U=[[x[j]*d0[i]%p for i,j in enumerate(idx)] for x in A]
        V=[[x[j] for j in idx] for x in B]
        C=[[x*y%p for x,y in zip(a,b)] for a,b in product(U,V)]
        J=null(C,p);assert len(J)==2 and all(sum(v)%p==0 for v in C)
        # Work with a second relation obtained by exact nullspace calculation,
        # not with the hidden nodes. It is an affine transform of those nodes.
        D=next(w for w in J if len(set(w))==len(w))
        raw_null=null(U,p);assert eq(raw_null,V+[[x*y%p for x,y in zip(D,v)] for v in V],p)
        # Recover V_{t+1}=V_t ∩ D^{-1}V_t through exact annihilators.
        A0=null(V,p);dims=[b];core=V
        for s in range(1,b):
            annih=null(core,p)
            core=null(annih+[[x*y%p for x,y in zip(D,r)] for r in annih],p);dims.append(len(core))
            assert len(core)==b-s
        assert all(core[0]);c=core[0]
        assert eq(V,[[x*pow(z,j,p)%p for x,z in zip(c,D)] for j in range(b)],p)
        g1=gweights(D,p)
        assert eq(U,[[g*pow(x,-1,p)*pow(z,j,p)%p for g,x,z in zip(g1,c,D)] for j in range(a)],p)
        return dims
    dims=[]
    visits=0
    for gone in combinations(range(N),2*f-2):
        idx=[j for j in range(N) if j not in gone]
        t=check_subset(idx)
        if not dims:dims=t
        visits+=1
    # Two-dimensional kernel on a+2 arbitrary input points recovers node
    # cross-ratios up to a common projective transformation.
    J0=list(range(a+2));ka=null([[x[j] for j in J0] for x in A],p)
    assert len(ka)==2
    pts=[norm_pair(w,p) for w in zip(*ka)]
    assert len(set(pts))==len(J0)
    inv=lambda x:pow(x,-1,p)
    def br(i,j):return (pts[i][0]*pts[j][1]-pts[i][1]*pts[j][0])%p
    for i in range(3,len(J0)):
        got=br(i,0)*br(1,2)*inv(br(i,2)*br(1,0)%p)%p
        expected=(z[i]-z[0])*(z[1]-z[2])*inv((z[i]-z[2])*(z[1]-z[0])%p)%p
        assert got==expected
    return dict(p=p,a=a,b=b,faults=f,total=N,puncture_controls=visits,full_kernel_dim=len(K),Krylov_chain_dims=dims,projective_cross_ratios=len(J0)-3)
def bitspan(v):
    B={}
    for x in v:
        while x:
            k=x.bit_length()-1
            if k not in B:B[k]=x;break
            x^=B[k]
    return B
def contain(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:return False
        x^=B[k]
    return True
def binary_dot_2():
    vec=[1,2,3]
    M=[a|((a<<2) if b&2 else 0) if b&1 else a<<2 for a,b in product(vec,repeat=2)]
    out={}
    for N in range(4,7):
        found=None;count=0
        for X in combinations_with_replacement(M,N):
            count+=1
            if all(contain(bitspan(v for t,v in enumerate(X) if t not in bad),9) for bad in combinations(range(N),2)):
                found=X;break
        assert bool(found)==(N==6)
        out[N]=dict(multisets_scanned=count,witness=found)
    return out, M
def matroid_control(M):
    counts=0;few=0
    # Every subset of the nonzero 2 by 2 binary rank-one locus.
    for n in range(1,10):
        for I in combinations(M,n):
            ds=[]
            for t in range(1,1<<n):
                selected=[k for k in range(n) if t>>k&1]
                if not contain(bitspan(I[j] for j in selected[:-1]),I[selected[-1]]):continue
                if any((q&t)==q for q in ds):continue
                ds.append(t)
            components=[1<<i for i in range(n)]
            for t in ds:
                hit=[x for x in components if x&t]
                if not hit:continue
                components=[x for x in components if not x&t]+[sum(hit)]
            assert sum(components)==(1<<n)-1
            for v in components:
                J=[x for i,x in enumerate(I) if v>>i&1]
                L=[(j&3) or (j>>2) for j in J];R=[int(j&3!=0)+2*int(j>>2!=0) for j in J]
                assert len(bitspan(J))>=len(bitspan(L))+len(bitspan(R))-1
                counts+=1
            few+=1
    return dict(subsets=few,component_rank_bound_checks=counts)
if __name__=='__main__':
    dot,M=binary_dot_2()
    print(json.dumps(dict(hidden_polynomial_equality_fixtures=[equality_control(4,3,1,29),equality_control(6,3,2,13),equality_control(3,3,3,17)],binary_two_term_dot_exact_fixed=dot,rank_one_matroid_controls=matroid_control(M)),indent=2))
