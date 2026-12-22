"""Finite exact algebra checks for the C960 moving and shifted block interfaces."""
from itertools import product
from random import Random
from fmm_C955_incremental_skew_audit import rank

def coefficients(nu,k,cache):
    return cache.get((nu,k),0)

def formal_block(p,ns,b,c,rng):
    # For each i and j, F_ij is an output vector c for each right physical basis b.
    F={(i,j,h,k):rng.randrange(p) for i,n in enumerate(ns)
       for j in range(n+1) for h,k in product(range(b),range(c))}
    def f(i,j,h,k):
        return F.get((i,j,h,k),0)
    AI=[(i,j) for i,n in enumerate(ns) for j in range(n+2)]
    out_lane0=[[f(i,j,h,k) for k in range(c)] for i,j in AI for h in range(b)]
    out_full=out_lane0+[[f(i,j-1,h,k) for k in range(c)] for i,j in AI for h in range(b)]
    e=rank(out_full,p)
    assert e==rank(out_lane0,p)
    A0=[[f(i,j,h,k) for i,j in AI] for h,k in product(range(b),range(c))]
    A1=[[f(i,j-1,h,k) for i,j in AI] for h,k in product(range(b),range(c))]
    a=rank(A0,p)
    assert (rank(A0+A1,p)-a)*(max(ns)+1)>=a
    M=[[f(i,j,h,k) for i,j in AI for k in range(c)] for h in range(b)]
    b_rank=rank(M,p)
    assert e<=a*b_rank
    for t in range(p):
        # q=(-t,1), contraction produces (-t+z) M(z), not evaluation at z=t.
        Bq=[[-t*f(i,j,h,k)+f(i,j-1,h,k) for i,j in AI for k in range(c)] for h in range(b)]
        assert rank(Bq,p)==b_rank
        for i,n in enumerate(ns):
            for h,k in product(range(b),range(c)):
                assert sum(pow(t,j,p)*(-t*f(i,j,h,k)+f(i,j-1,h,k)) for j in range(n+2))%p==0
    return e

def derivative(p,nu,t,rng):
    # The physical u_i(t) basis can always be further changed by a fixed matrix.
    # Check the literal product rule contraction with q, including p|exponent.
    cs=[rng.randrange(p) for j in range(nu+1)]
    u=sum(c*pow(t,j,p) for j,c in enumerate(cs))%p
    du=sum(j*c*pow(t,j-1,p) for j,c in enumerate(cs) if j>=1)%p
    A=(u,u*t)
    AD=(du,t*du+u)
    q=(-t,1)
    assert sum(x*y for x,y in zip(A,q))%p==0
    assert sum(x*y for x,y in zip(AD,q))%p==u
    # Polynomial chain coefficient span: e_j⊗lane0+e_{j-1}⊗lane1.
    C=[[int(j==h) if k==0 else int(j-1==h)
        for h in range(nu+1) for k in range(2)] for j in range(nu+2)]
    assert rank(C,p)==nu+2

def graph_bracket(rows,G,p):
    return [[x[i]*y[j]-x[j]*y[i] for i,j in G]
            for x in rows[0] for y in rows[1]]

def mixed_controls(p,rng):
    for n in range(3,10):
        for d in range(1,n+1):
            G=[(i,n+(i+a)%n) for i in range(n) for a in range(d)]
            V=[[int(i==j) for j in range(2*n)] for i in range(2*n)]
            pivot=sorted(rng.sample(range(n),rng.randrange(1,n+1)))
            # Perturb physical row coordinate basis to dense left-only U.
            U=[]
            for i in pivot:
                u=V[i].copy()
                for j in range(n):
                    if j not in pivot:u[j]=rng.randrange(p)
                U.append(u)
            S=set(pivot)
            W=[v for j,v in enumerate(V) if j not in S]
            incident=[e for e,(i,j) in enumerate(G) if i in S or j in S]
            assert len(incident)==d*len(pivot)
            C=graph_bracket([U,W],G,p)
            assert rank([[x[e] for e in incident] for x in C],p)==len(incident)
            D=graph_bracket([W,U],G,p)
            assert rank(C+D,p)==rank(C,p)==rank(D,p)
            # Signed two-term diagonal formulas compare both nuisance terms
            # without any division; finite p2 included in the basic P−D proof.
            for i,j in G:
                xi,xj,yi,yj=[rng.randrange(p) for _ in range(4)]
                pp=(xi+xj)*(yj-yi)
                pm=(xi-xj)*(yj+yi)
                edge=xi*yj-xj*yi
                assert (pp-edge-xj*yj+xi*yi)%p==0
                assert (pp+pm-2*edge)%p==0

if __name__=='__main__':
    rng=Random(960)
    for p in (2,3,5,7,11):
        total=0
        for j in range(120):
            ns=[rng.randrange(0,8) for _ in range(rng.randrange(1,5))]
            total+=formal_block(p,ns,rng.randrange(1,7),rng.randrange(1,11),rng)
            derivative(p, rng.randrange(0,14), rng.randrange(p),rng)
        mixed_controls(p,rng)
        print(f'p={p}: 120 shifted-block rank/reconstruction probes (sum e={total}), 120 derivative/chain probes, 42 graph brackets',flush=True)
