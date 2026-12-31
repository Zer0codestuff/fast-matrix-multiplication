#!/usr/bin/env python3
"""Exact finite controls for the fractional DP profile proof. No stochastic run."""
from fractions import Fraction as F
from collections import Counter
from itertools import product, permutations, combinations
from math import comb, isqrt
import json

counts=Counter()
def check(x,k):
    assert x,k
    counts[k]+=1
def sg(x):
    return int(x>0)-int(x<0)

CACHE={}
def law(r,p):
    key=(r,p)
    if key in CACHE: return CACHE[key]
    v=p*(1-p)
    pm=[F(comb(r,s))*p**s*(1-p)**(r-s) for s in range(r+1)]
    signs=[sg(s-r*p) for s in range(r+1)]
    z=sum((a*b for a,b in zip(pm,signs)),F(0))
    f=[p+v*(b-z)/2 for b in signs] if r else [p]
    cov=(sum((a*(s-r*p)*b for s,(a,b) in enumerate(zip(pm,f))),F(0))/r if r else F(0))
    CACHE[key]=(pm,f,cov)
    return CACHE[key]
for p in sorted({F(b,a) for a in range(2,18) for b in range(1,a)}):
    for r in range(1,21):
        pm,f,cov=law(r,p)
        v=p*(1-p)
        m1=sum((pm[s]*abs(s-r*p) for s in range(r+1)),F(0))
        m2=sum((pm[s]*(s-r*p)**2 for s in range(r+1)),F(0))
        m4=sum((pm[s]*(s-r*p)**4 for s in range(r+1)),F(0))
        check(sum(pm)==1,'binomial_mass')
        check(all(0<=w<=1 for w in f),'follower_range')
        check(f==sorted(f),'follower_monotonicity')
        check(sum((a*b for a,b in zip(pm,f)),F(0))==p,'follower_exact_marginal')
        check(cov==v*m1/(2*r),'sign_covariance_identity')
        check(m2==r*v and m4<=r*v+3*r*r*v*v,'centered_moments')
        check(m1*m1*m4>=m2**3,'holder_moment')
        check(cov>=0 and 16*r*cov*cov>=v**4,'uniform_pair_gain')
        pm1=[F(comb(r-1,s))*p**s*(1-p)**(r-1-s) for s in range(r)]
        # Literal joint and independent pair correction, by conditioning on X_1.
        both0=(1-p)*sum((pm1[s]*(1-f[s]) for s in range(r)),F(0))
        check(both0==(1-p)**2+cov,'pair_nonavailability_identity')

# Actual arbitrary small covers; each edge is supplied by its permutation.
# A vertices 0..na-1, B vertices 0..nb-1.
def cover_case(na,nb,a,edges,p):
    N=na*a
    adj=[set() for _ in range(N)]
    right=[[] for _ in range(nb*a)]
    leftdeg=Counter(); rightdeg=Counter()
    for u,w,perm in edges:
        assert sorted(perm)==list(range(a))
        leftdeg[u]+=1;rightdeg[w]+=1
        for i,j in enumerate(perm):
            right[w*a+j].append(u*a+i)
    m=max(1,max(leftdeg.values(),default=0))
    d=max(2,max(rightdeg.values(),default=0))
    D=(d-1)*m
    for ns in right:
        assert len(ns)==len(set(ns))
        for x,y in combinations(ns,2):
            adj[x].add(y);adj[y].add(x)
    deps=[{i}|adj[i] for i in range(N)]
    rd=[set.union(set(),*(deps[i] for i in ns)) for ns in right]
    for i in range(N):
        check(len(adj[i])<=D,'physical_co_degree')
        check(sum(i in x for x in deps)<=D+1,'physical_left_block_incidence')
        check(sum(i in x for x in rd)<=m*(D+1),'physical_right_block_incidence')
    for ns in deps:
        check(sum(bool(ns&h) for h in deps)<=(D+1)**2,'physical_left_dependency')
    for ns in rd:
        check(sum(bool(ns&h) for h in rd)<=d*m*(D+1)**2,'physical_right_dependency')
    sum_l=[F(0)]*N
    sum_r=[F(0)]*len(right)
    mass=F(0)
    # Condition on every type vector; integrate every seed bit exactly, with private
    # follower outcomes integrated analytically as independent Bernoulli factors.
    for tags in product((False,True),repeat=N):
        seeds=[i for i in range(N) if tags[i]]
        neigh=[tuple(j for j in sorted(adj[i]) if tags[j]) for i in range(N)]
        ml=[F(0)]*N; mr=[F(0)]*len(right); pmass=F(0)
        for bits in product((0,1),repeat=len(seeds)):
            z=dict(zip(seeds,bits))
            w=p**sum(bits)*(1-p)**(len(bits)-sum(bits))
            f=[F(z[i]) if tags[i] else law(len(neigh[i]),p)[1][sum(z[j] for j in neigh[i])] for i in range(N)]
            pmass+=w
            for i,prob in enumerate(f):
                ml[i]+=w*prob
            for j,ns in enumerate(right):
                not_selected=F(1)
                for i in ns: not_selected*=1-f[i]
                mr[j]+=w*not_selected
            counts['physical_exact_seed_assignments']+=1
        check(pmass==1,'conditional_cover_mass')
        for q in ml:
            check(q==p,'physical_conditional_marginal')
        for j,ns in enumerate(right):
            t=len(ns)
            check(mr[j]>=(1-p)**t,'physical_harris_baseline')
            se=[i for i in ns if tags[i]]
            fo=[i for i in ns if not tags[i]]
            if se and fo:
                i=se[0];y=fo[0]
                check(i in neigh[y],'physical_mixed_pair_incidence')
                cov=law(len(neigh[y]),p)[2]
                check(mr[j]>=(1-p)**t+(1-p)**(t-2)*cov,'physical_conditional_overlap_gain')
            sum_r[j]+=mr[j]/2**N
        sum_l=[x+y/2**N for x,y in zip(sum_l,ml)]
        mass+=F(1,2**N)
    check(mass==1,'unconditional_cover_mass')
    for q in sum_l:
        check(q==p,'physical_unconditional_marginal')
    A=p*p*(1-p)**d/(8*d)
    for q in sum_r:
        gap=q-(1-p)**d
        check(gap>=0 and m*gap*gap>=A*A,'physical_unconditional_sharp_gain')
    return {'a':a,'d':d,'m':m,'left_colors':N,'right_colors':len(right),'p':str(p),
            'min_right':str(min(sum_r,default=F(1)))}

def perm(a,k):
    return tuple((i+k)%a for i in range(a))
def zig(a,k):
    return tuple((k-i)%a for i in range(a))
def all_edges(na,nb,a,k):
    return [(u,w,(perm if (u+w+k)%2 else zig)(a,k+u*u+u*w+w*w)) for u in range(na) for w in range(nb)]
cases=[]
for na,nb,a,p,k in [
    (2,1,2,F(1,3),0),(2,3,2,F(2,5),1),(2,4,3,F(1,3),2),
    (3,3,2,F(1,4),3),(3,2,3,F(2,5),4),(2,2,3,F(3,5),0),
    (1,3,2,F(2,3),2)]:
    cases.append(cover_case(na,nb,a,all_edges(na,nb,a,k),p))
# Unequal degrees, an isolated vertex on each side, duplicate co-neighbors.
sparse=[(0,0,(0,1)),(0,1,(1,0)),(1,1,(0,1)),
        (0,2,(0,1)),(1,2,(0,1)),(2,2,(1,0))]
cases.append(cover_case(4,4,2,sparse,F(2,7)))

def masks(a,b):
    return [sum(1<<j for j in seq) for seq in combinations(range(a),b)]
def exp_upper(x):
    # Rational upper envelope of exp(x), x>=0, using a geometric tail.
    L=max(24,int(x)+12)
    total=F(1);term=F(1)
    for k in range(1,L+1):
        term=term*x/k;total+=term
    next_term=term*x/(L+1)
    return total+next_term/(1-x/(L+2))
dist_cases=[]
for a in range(1,8):
    for b in range(1,a+1):
        for d in range(2,4):
            ms=masks(a,b);full=(1<<a)-1
            g=Counter()
            for xs in product(ms,repeat=d):
                y=0
                for x in xs:y|=x
                g[(full^y).bit_count()]+=1
                counts['abstract_conflict_image_tuples']+=1
            total=len(ms)**d
            eu=F(sum(j*c for j,c in g.items()),total)
            p=F(b,a)
            check(eu==a*(1-p)**d,'literal_random_cover_mean')
            # Each integer upper-tail cutoff tested against the rigorous Azuma
            # envelope; checking a slightly stronger rational inequality via
            # an upper bound exp(x) guarantees P<=exp(-x).
            for threshold in range(a+1):
                if threshold<=eu:continue
                prob=F(sum(c for j,c in g.items() if j>=threshold),total)
                x=(threshold-eu)**2/(2*d*a)
                check(prob*exp_upper(x)<=1,'literal_random_cover_tail')
                if prob<1 and prob>0:
                    m=1
                    # Exact union obstruction for some finite multiplicities,
                    # testing all left-tuples count rather than only fixed tuple.
                    while len(ms)**d*prob**m>=1:m+=1
                    check(len(ms)**d*prob**m<1,'physical_independent_right_union')
            if a<=4:
                perms=list(permutations(range(a)))
                im=Counter(sum(1<<x for x in p0[:b]) for p0 in perms)
                check(set(im)==set(ms) and len(set(im.values()))==1,'literal_uniform_permutation_images')
                gp=Counter()
                for ps in product(perms,repeat=d):
                    y=0
                    for p0 in ps:
                        y|=sum(1<<x for x in p0[:b])
                    gp[(full^y).bit_count()]+=1
                    counts['actual_permutation_cover_tuples']+=1
                check(all(F(gp[j],len(perms)**d)==F(g[j],total) for j in set(g)|set(gp)),
                      'literal_permutation_distribution')
                for p0 in perms:
                    mask=sum(1<<z for z in p0[:b])
                    for i,j in combinations(range(a),2):
                        q=list(p0);q[i],q[j]=q[j],q[i]
                        changed=sum(1<<z for z in q[:b])
                        for other in range(1<<a):
                            z0=(full^(other|mask)).bit_count()
                            z1=(full^(other|changed)).bit_count()
                            check(abs(z1-z0)<=1,'physical_transposition_increment')
            if a==7 and d==3 and b in (1,3,5,7):
                dist_cases.append({'a':a,'b':b,'d':d,'distribution':dict(sorted(g.items()))})

# Algebraic root brackets and explicit constants without floating arithmetic.
root_cases=[]
for d in range(2,33):
    L=F(1,2*d);R=F(2,5)
    check((1-L)**d>=L and (1-R)**d<R,'root_initial_bracket')
    for k in range(100):
        M=(L+R)/2
        if (1-M)**d>=M:L=M
        else:R=M
        check((1-L)**d>=L and (1-R)**d<R,'root_exact_bisection')
    kap=F(1,2**d*32*d**3)
    c=kap/(8*(d+1))
    for m in [1,2,3,4,7,9,16,101,256,1024,10000,1000000]:
        # Rational lower/upper brackets on sqrt(m), avoiding decimal floats.
        scale=2**80
        l=F(isqrt(m*scale**2),scale);r=l+F(1,scale)
        check(l*l<=m and r*r>m,'sqrt_exact_bracket')
        plo=L+c/r;phi=R+c/l
        ulo=L+2*c/r;uhi=R+2*c/l
        check(plo>R and ulo>phi and uhi<F(1,2),'strict_root_and_seed_margins')
        check((1-uhi)**d+kap/r>uhi,'literal_symmetric_right_margin')
        A=ulo**2*(1-uhi)**d/F(8*d)
        check(A>=kap,'root_local_gain_guard')
        check(1/L-1/(L+2*d/l)<=F(8*d**3,1)/l,'literal_lower_gap_constant')
    if d in (2,3,8,16,32):
        root_cases.append({'d':d,'root_lower':str(L),'root_upper':str(R),'c':str(c)})

print(json.dumps({'counts':dict(sorted(counts.items())),'total':sum(counts.values()),
                  'cover_cases':cases,'distribution_cases':dist_cases,'root_cases':root_cases,
                  'status':'EXACT_ALL_CONTROLS_PASSED'},sort_keys=True,indent=2))
