#!/usr/bin/env python3
"""Exact finite controls: indexed perfect/level trees and soft update law."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
from math import comb
import json
C=Counter()
def ck(key,x):
    assert x,key
    C[key]+=1

@lru_cache(None)
def child(H,x,y):
    return tuple(h for h in H if h[x]>>y&1)

@lru_cache(None)
def perfect(H,xs,k,q,fixed):
    if not H:return False
    if not xs:return True
    for i in (range(1) if fixed else range(len(xs))):
        x=xs[i]; rem=xs[:i]+xs[i+1:]
        if sum(perfect(child(H,x,y),rem,k,q,fixed) for y in range(q))>=k+1:
            return True
    return False

@lru_cache(None)
def family(H,xs,k,q,fixed):
    if not H:return frozenset()
    return frozenset(I for I in range(1<<len(xs))
                     if perfect(H,tuple(x for i,x in enumerate(xs) if I>>i&1),k,q,fixed))

def mass(A,w):
    return sum((w**I.bit_count() for I in A),F(0))

def state(H,xs,k,q,w,fixed):
    # Current occurrence first in this tuple (given fixed order if fixed).
    V=family(H,xs,k,q,fixed)
    Ufam=family(H,xs[1:],k,q,fixed)
    Ifam={J>>1 for J in V if J&1}
    ck("literal_parent_decomposition",V==frozenset({J<<1 for J in Ufam}|{(J<<1)|1 for J in Ifam}))
    ck("extension_subset_heredity",Ifam<=Ufam)
    U=mass(Ufam,w);I=mass(Ifam,w);FF=mass(V,w)
    ck("literal_weighted_parent",FF==U+w*I and U>=1)
    sub=[family(child(H,xs[0],y),xs[1:],k,q,fixed) for y in range(q)]
    for J in Ufam-Ifam:
        ck("nonextending_subset_multiplicity",sum(J in z for z in sub)<=k)
    for J in Ufam:
        if sum(J in z for z in sub)>=k+1:
            ck("literal_k_plus_one_root_lift",J in Ifam)
    p=[mass(z-Ifam,w)/(U-I) if U>I else F(0) for z in sub]
    A=[mass(z,w) for z in sub]
    ck("marginal_polytope",sum(p)<=k and all(0<=v<=1 for v in p))
    for a,v in zip(A,p):
        ck("weighted_child_upper",a<=I+(U-I)*v)
        if w==1:
            ck("random_realizable_ratio",2*a<=FF*(1+v))
        if a>0:
            ck("nonempty_child_lower",a>=1)
    if w==F(1,k) and q>k:
        order=sorted(A,reverse=True)
        ck("deterministic_k_plus_one_rank_drop",(k+1)*order[k]<=k*FF)
    return U,I,FF,A,p

for q,k,m,tcap in ((2,1,2,4),(3,1,2,3),(3,2,2,3),(4,2,1,3)):
    pools=[1<<y for y in range(q)]
    if k>1 and q<=3:
        pools += [sum(1<<v for v in yy) for yy in combinations(range(q),k)]
    # Exhaust small whole singleton and separately whole equal-list universes.
    sizes=[1]+([k] if k>1 else [])
    for hs in sizes:
        if q**m>16 and hs==1:continue
        vs=tuple(product([sum(1<<v for v in yy) for yy in combinations(range(q),hs)],repeat=m))
        if len(vs)>12:continue
        for z in range(1,1<<len(vs)):
            H=tuple(v for j,v in enumerate(vs) if z>>j&1)
            for n in range(1,tcap+1):
                for xs in product(range(m),repeat=n):
                    for fixed in (False,True):
                        for w in set((F(1),F(1,k),F(1,8))):
                            state(H,xs,k,q,w,fixed)

def ln_lower(x,terms=24):
    a=(x-1)/(x+1)
    return 2*sum((a**(2*j+1)/F(2*j+1) for j in range(terms)),F(0))

# Literal adaptive soft prior and comparator-conditioned law over full masks.
def run_laws(H,xs,ys,h,k,q,eps,fixed):
    L0=mass(family(H,xs,k,q,fixed),eps)
    PP=QQ=EF=F(0)
    for mask in range(1<<len(xs)):
        V=H; P=Q=F(1); f=surplus=F(0); drop_prod=F(1); update_prod=F(1)
        wrong_fac=F(1); usum=F(0); good_update_loss=F(0)
        for t,y in enumerate(ys):
            U,I,parent,A,p=state(V,xs[t:],k,q,eps,fixed)
            r=A[y]/U; u=I/U
            alpha=eps*r/(1-eps+eps*r)
            up=bool(mask>>t&1)
            P*=alpha if up else 1-alpha
            hc=bool(h[xs[t]]>>y&1)
            Q*= (eps if up else 1-eps) if hc else (0 if up else 1)
            if hc:f+=1-p[y]
            else:surplus+=p[y]
            if Q:
                ck("alt_h_preserved",h in V)
                ck("fractional_deficit_guard",1-p[y]<=1-r+u)
                usum+=u
                drop_prod*=1+eps*u
                if up:
                    ck("pointwise_update_lr",eps/alpha<=1/r)
                    good_update_loss+=1-r
                    update_prod*=1/r
                elif hc:
                    ck("pointwise_correct_skip_lr",(1-eps)/(1-alpha)<=1)
                else:
                    fac=1/(1-alpha)
                    ck("pointwise_wrong_skip_lr",fac<=1+2*eps*r and r<=p[y]+u)
                    wrong_fac*=1+2*eps*r
            if up:
                if not P:break
                V=child(V,xs[t],y)
        PP+=P;QQ+=Q
        if Q:
            ck("full_alt_support",P>0 and h in V)
            ck("actual_potential_product",drop_prod*update_prod==L0)
            ck("soft_density_product",Q/P<=update_prod*wrong_fac)
            # Exact rational lower approximation to log potential validates
            # the telescoping path ledger (the proof uses elementary logs).
            ell=ln_lower(L0)
            ck("actual_fractional_potential_ledger",eps*usum/2+good_update_loss<=ell)
            ck("soft_density_rational_guard",
               Q/P<=L0**5*sum(( (2*eps*surplus)**j / F(__import__('math').factorial(j)) for j in range(17)),F(0)))
            EF+=Q*f
    ck("literal_prior_and_alt_normalized",PP==QQ==1)
    ck("alt_expected_deficit",eps*EF<=3*ln_lower(L0))

for k,q in ((1,2),(2,3),(3,4)):
    # exact-size and singleton comparator instances
    for hs in set((1,k)):
        base=[sum(1<<i for i in z) for z in combinations(range(q),hs)]
        Hfull=tuple(product(base,repeat=2))
        Hs=[Hfull,tuple(h for i,h in enumerate(Hfull) if i%2==0),
            tuple(h for i,h in enumerate(Hfull) if i%3!=1)]
        for H in Hs:
            H=tuple(H)
            for xs in ((0,1,0),(1,0,1),(0,0,1,1)):
                for ys in product(range(q),repeat=len(xs)):
                    # Cover each first/last possible comparator.
                    for h in set((H[0],H[-1])):
                        for fixed in (False,True):
                            run_laws(H,xs,ys,h,k,q,F(1,4),fixed)

# Actual lower classes, including fixed-order and repeated occurrence checks.
for k in (1,2,3):
    q=2*k
    pools=[(1<<k)-1,((1<<k)-1)<<k]
    for m in (1,2,3):
        for singleton in (False,True):
            H=set()
            for cut in range(m+1):
                seq=[pools[int(i>=cut)] for i in range(m)]
                if singleton:
                    H.update(product(*[[1<<j for j in range(q) if p>>j&1] for p in seq]))
                else:H.add(tuple(seq))
            H=tuple(sorted(H))
            for fixed in (False,True):
                for i in range(m):
                    ck("actual_threshold_group_one",perfect(H,(i,),k,q,fixed))
                    for j in range(m):
                        ck("actual_threshold_group_no_two",not perfect(H,(i,j),k,q,fixed))
            for ys in product(range(q),repeat=m):
                Q=tuple(sorted(set(tuple([pools[0]]*m) for _ in range(1))|{tuple([pools[1]]*m)}))
                best=max(sum(h[i]>>y&1 for i,y in enumerate(ys)) for h in Q)
                a=sum(y<k for y in ys)
                ck("literal_agnostic_pool_majority",best==max(a,m-a))
    # Independent product lower for two groups of one point each.
    H=tuple(product(pools,repeat=2))
    for fixed in (False,True):
        ck("product_perfect_two",perfect(H,(0,1),k,q,fixed))
        for xs in product(range(2),repeat=3):
            ck("product_no_three",not perfect(H,xs,k,q,fixed))

# Actual deterministic forbidden-pair CSP with injective row colors,
# n=k+1. Every forced label can constrain at most one later point.
for k in (2,3,4,5):
    q=k+1;n=k+1;safe=k
    colors={(i,j):list(z for z in range(n) if z!=i).index(j)
            for i in range(n) for j in range(n) if i!=j}
    def legal(labels):
        return all(not(labels[i]==colors[i,j] and labels[j]==colors[j,i])
                   for i in range(len(labels)) for j in range(i+1,len(labels)))
    def visit(prefix,forced):
        i=len(prefix)
        ck("literal_forbidden_pair_legal_prefix",legal(prefix))
        if i==n:
            ck("injective_bucket_forced_lower",len(forced)*2>=n)
            ck("actual_all_labels_legal",legal(prefix))
            return
        free=not any(prefix[j]==colors[j,i] for j in forced)
        if free:
            for y in range(q):
                visit(prefix+(y,),forced+(i,))
        else:visit(prefix+(safe,),forced)
    visit((),())
    if k<=3:
        H=tuple(tuple(1<<v for v in y) for y in product(range(q),repeat=n) if legal(y))
        for i in range(n):
            ck("literal_csp_one",perfect(H,(i,),k,q,True))
            for j in range(n):
                ck("literal_csp_no_perfect_pair",not perfect(H,(i,j),k,q,False))

# Scales: use rational guard s_j^2 >= 1024^2 dT and verify eps^2T,
# cap/terminal residual with no floating arithmetic.
for d in (1,2,5,13,100):
    for x in (1024**2,10**7,10**9,10**12,10**20):
        T=d*x;j=0;s=F(T)
        while s*s>=1024**2*d*T:
            e=F(256*d*(j+1),1)/s
            ck("scale_epsilon_guard",0<e<=F(1,4))
            ck("scale_epsilon_squared",e*e*T<=F(d*(j+1)**2,16))
            ck("scale_epsilon_T_bound",(e*T)**2<=F(d*T*(j+1)**2,16))
            s/=4;j+=1
        ck("terminal_scale_residual",(4*s)**2<4096**2*d*T)
print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values()),"status":"PASS"},sort_keys=True,indent=2))
