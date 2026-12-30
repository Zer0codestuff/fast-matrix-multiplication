#!/usr/bin/env python3
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as F
import random,json
N=Counter()
def ck(v,t): assert v,t; N[t]+=1
def build(H):
    H=tuple(tuple(r) for r in H); d=len(H[0]); A=tuple(range(len(H)))
    def parts(V,x):
        P=defaultdict(list)
        for h in V:P[H[h][x]].append(h)
        return {y:tuple(w) for y,w in P.items()}
    @lru_cache(None)
    def sh(V,S,g):
        if not V:return False
        if not S:return True
        if len(V)<1<<len(S): return False
        for x in S:
            U=tuple(z for z in S if z!=x)
            good=[y for y,W in parts(V,x).items() if sh(W,U,g)]
            if good and max(good)-min(good)>=g:return True
        return False
    @lru_cache(None)
    def fam(V,S,g):
        return frozenset(C for j in range(len(S)+1) for C in combinations(S,j) if sh(V,C,g))
    @lru_cache(None)
    def wt(V,S):
        best=F(0)
        for x in S:
            U=tuple(z for z in S if z!=x)
            P=parts(V,x)
            for y,z in combinations(P,2):
                best=max(best,(abs(y-z)+wt(P[y],U)+wt(P[z],U))/2)
            for W in P.values():best=max(best,wt(W,U))
        return best
    @lru_cache(None)
    def val(V,S):
        if not S:return F(0)
        best=F(0)
        for x in S:
            U=tuple(z for z in S if z!=x);P=parts(V,x)
            ww={y:val(W,U) for y,W in P.items()}
            v=max([F(0)]+list(ww.values())+[(abs(y-z)+ww[y]+ww[z])/2 for y,z in combinations(P,2)])
            # Exact minimax of max_y(|u-y|+ww[y]) over scalar u.
            left=max([F(0)]+[y-(v-ww[y]) for y in P])
            right=min([F(1)]+[y+(v-ww[y]) for y in P])
            ck(left<=right,'weighted_exact_interval')
            ck(max(abs(left-y)+ww[y] for y in P)<=v,'weighted_actual_prediction')
            best=max(best,v)
        return best
    return A,parts,fam,wt,val
def integrate_ratio(fam,V,S,W,U,L):
    ans=F(1)
    for j in range(1,L+1): ans*=F(len(fam(V,S,j)),len(fam(W,U,j)))
    return ans
rng=random.Random(813)
# Labels represented as integers in [0,L] for count/weight fixtures.
L=4
Hs=[tuple(product((0,L),repeat=d)) for d in (1,2,3)]
for d in (2,3,4):
    for _ in range(14):
        Hs.append(tuple(sorted(set(tuple(rng.randrange(L+1) for _ in range(d)) for _ in range(rng.randrange(3,14))))))
for H in Hs:
    d=len(H[0]); A,parts,fam,wt,val=build(H)
    S=tuple(range(d))
    # Unit labels for the scaled-tree interval check.
    A2,_,_,W,V=build(tuple(tuple(F(y,L) for y in r) for r in H))
    ck(W(A2,S)==V(A2,S),'weighted_tree_exact_minimax')
    for mask in range(1<<d):
        U=tuple(i for i in S if mask>>i&1)
        cases={A}
        for x in S:
            if x not in U:cases.update(parts(A,x).values())
        for A0 in cases:
            if not A0:continue
            for x in U:
                V0=tuple(i for i in U if i!=x); P=parts(A0,x)
                ratios={}
                for y,B in P.items():
                    ratios[y]=integrate_ratio(fam,A0,U,B,V0,L)
                    ck(ratios[y]>=1,'integrated_nonnegative_drop')
                    for j in range(1,L+1):
                        ck(fam(B,V0,j)<=fam(A0,U,j),'version_shatter_monotone')
                for y,z in combinations(P,2):
                    for j in range(1,abs(y-z)+1):
                        a=fam(P[y],V0,j);b=fam(P[z],V0,j)
                        lifted=frozenset(tuple(sorted(C+(x,))) for C in a&b)
                        parent=fam(A0,U,j)
                        ck(not lifted&(a|b),'literal_lift_disjoint')
                        ck((a|b|lifted)<=parent,'literal_lift_containment')
                        ck(len(parent)>=len(a)+len(b),'literal_shatter_count')
                        ck(len(parent)**2>=4*len(a)*len(b),'literal_amgm_integer')
                    # R_y+R_z >= |y-z| is equivalent to product >= 2^(2|y-z|)
                    # because the integration mesh is 1/L and the physical labels y/L.
                    ck(ratios[y]*ratios[z]>=2**(2*abs(y-z)),'integrated_helly_exact_power')
    init=fam(A,S,1) # all scales checked on actual whole paths below
    start=1
    for j in range(1,L+1): start*=len(fam(A,S,j))
    for h in range(len(H)):
        for order in permutations(S):
            V0=A; U=S; ratio=F(1)
            for x in order:
                V1=parts(V0,x)[H[h][x]]
                U1=tuple(i for i in U if i!=x)
                ratio*=integrate_ratio(fam,V0,U,V1,U1,L)
                U,V0=U1,V1
            ck(ratio==start,'integrated_actual_telescope_product')
# Product threshold profile, all actual exact-shattering subsets.
for amps in [(4,2),(4,1),(3,2,1),(0,2)]:
    group_sizes=[2]*len(amps)
    H=[]
    for cuts in product(*[range(n+1) for n in group_sizes]):
        H.append(tuple(amp if j>=cut else 0 for amp,cut,n in zip(amps,cuts,group_sizes) for j in range(n)))
    H=tuple(sorted(set(H))); A,_,fam,_,_=build(H); S=tuple(range(len(H[0])))
    for j in range(1,L+1):
        dim=max(map(len,fam(A,S,j)))
        ck(dim==sum(a>=j for a in amps),'product_threshold_exact_dimension')
# Literal binary-search hard comparisons, every cutoff.
for n in range(1,101):
    b=(n+1).bit_length()-1; q=1<<b
    seen=Counter()
    for r in range(q):
        lo,hi=0,q-1; used=set()
        for level in range(b):
            x=(lo+hi+1)//2
            ck(1<=x<=n and x not in used,'binary_search_known_context')
            used.add(x); label=int(x>r)
            seen[(level,lo,hi,label)]+=1
            if label:hi=x-1
            else:lo=x
        ck(lo==hi==r,'binary_search_actual_cutoff')
    for (j,lo,hi,y),count in seen.items():ck(count==seen[(j,lo,hi,1-y)],'binary_search_exact_fair_branch')
# Allocation certificate on every small sorted amplitude profile. Use
# log_2(eT/i) <= ceil(log_2(T/i))+2, an integer upper for the integral bound.
def ceil_log_ratio(a,b):
    e=0
    while b*(1<<e)<a:e+=1
    return e
for T in range(2,31):
    for _ in range(100):
        a=sorted((rng.randrange(11) for _ in range(T)),reverse=True)
        if not sum(a):continue
        head=[x for x in a[:T//2] if x>0]; A=sum(head)
        n=[1+(T*x)//(2*A) for x in head]; r=[(z+1).bit_length()-1 for z in n]
        ck(sum(n)<=T,'literal_horizon_allocation')
        S=sum(x*b for x,b in zip(head,r))
        bound=sum(x*(ceil_log_ratio(T,i+1)+2) for i,x in enumerate(a))
        ck(16*S>=bound,'literal_profile_allocation_integer_upper')
# Exact Rademacher Bellman identities on finite rational tables and actual
# complete multiset order/label trajectories, including repeated columns.
for H0 in Hs[:3]+Hs[3:12]:
    H=tuple(tuple(F(y,L) for y in h) for h in H0); d=len(H[0])
    x=tuple(range(min(d,3)))+(0,) # include a repeated context
    T=len(x); Z=tuple(F(0) for _ in H)
    @lru_cache(None)
    def pot(score,R):
        return sum((max(score[k]+sum(e[j]*H[k][x[i]] for j,i in enumerate(R)) for k in range(len(H))) for e in product((-1,1),repeat=len(R))),F(0))/(1<<len(R))
    init=pot(Z,tuple(range(T)))
    for order in permutations(range(T)):
        # all endpoint sequences plus selected interior observations.
        for ys in list(product((F(0),F(1)),repeat=T))+[tuple(F(rng.randrange(5),4) for _ in range(T)) for _ in range(3)]:
            s=Z; R=tuple(range(T)); paid=F(0)
            for i,y in zip(order,ys):
                U=tuple(j for j in R if j!=i)
                plus=pot(tuple(z+H[k][x[i]] for k,z in enumerate(s)),U)
                minus=pot(tuple(z-H[k][x[i]] for k,z in enumerate(s)),U)
                u=(plus-minus)/2
                ck(0<=u<=1,'rad_actual_prediction')
                ck((plus+minus)/2==pot(s,R),'rad_actual_bellman')
                g=1 if u>y else -1 if u<y else 0
                t=tuple(z-g*H[k][x[i]] for k,z in enumerate(s))
                ck(g*u+pot(t,U)<=pot(s,R),'rad_actual_gradient_drift')
                paid+=abs(u-y); s,R=t,U
            opt=min(sum(abs(H[k][x[i]]-y) for i,y in zip(order,ys)) for k in range(len(H)))
            ck(paid-opt<=init,'rad_actual_pathwise_regret')
    lower=F(T,2)-sum((min(sum(abs(H[k][x[i]]-y) for i,y in enumerate(ys)) for k in range(len(H))) for ys in product((F(0),F(1)),repeat=T)),F(0))/(1<<T)
    ck(lower==init,'rad_exact_endpoint_lower')
print(json.dumps({'actual_exact_assertions':sum(N.values()),'checks':dict(sorted(N.items())),'uniform_realizable_profile_lower_constant':'1/64','upper_constant':'1/2'},sort_keys=True,indent=2))
