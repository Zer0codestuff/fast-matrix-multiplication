#!/usr/bin/env python3
"""Exact finite controls for the proper IID binary classification theorem."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
import json, math

checks=Counter()
def check(key, condition):
    if not condition: raise AssertionError(key)
    checks[key]+=1

def words(m): return list(product((0,1), repeat=m))
def trace(h, A): return tuple(h[i] for i in A)
def vc(H,m):
    return max((len(A) for k in range(m+1) for A in combinations(range(m),k)
                if len({trace(h,A) for h in H})==2**k), default=-1)
def loss(h, a): return int(h[a//2]!=a%2)
def risk(h,P): return sum(p*loss(h,a) for a,p in enumerate(P))
def emp(h,S): return F(sum(loss(h,a) for a in S),len(S)) if S else F(0)
def measure(w):
    s=sum(w); return tuple(F(a,s) for a in w)
def prod(xs):
    p=F(1)
    for x in xs:p*=x
    return p

# All actual nonempty 3-coordinate binary classes, clopen pattern partitions,
# finite cover/first-stratum selection with exact risk-gap conditions.
W=words(3)
law_weights=((1,2,3,4,5,6),(6,0,1,1,3,2),(4,4,1,1,2,2),(0,8,2,0,1,4),(1,0,0,1,0,2))
for mask in range(1,1<<len(W)):
    H=[h for i,h in enumerate(W) if mask>>i&1]
    d=vc(H,3)
    for k in range(4):
        A=tuple(range(k))
        groups={p:[h for h in H if trace(h,A)==p] for p in {trace(h,A) for h in H}}
        check("clopen_partition", sorted(h for G in groups.values() for h in G)==H)
        for G in groups.values():
            check("closed_stratum_VC_monotone",vc(G,3)<=d)
            for h in G:
                check("fixed_prefix_not_shattered",all(not len({a[j] for a in G})>1 for j in A))
    strata=[H[::2],H[1::2]]
    strata=[S for S in strata if S]+[H]
    for w in law_weights:
        P=measure(w)
        exact={h:risk(h,P) for h in H}
        a=[min(exact[h] for h in S) for S in strata]
        opt=min(a); i0=a.index(opt)
        for sample in product(range(6),repeat=2):
            b=[min(emp(h,sample) for h in S) for S in strata]
            e=max(abs(x-y) for x,y in zip(a,b))
            for t in (4*e,F(1,2),F(1)):
                sel=next(i for i,v in enumerate(b) if v<=min(b)+t)
                if e<=t/4 and all(v>opt+2*t for v in a[:i0]):
                    check("first_true_optimal_stratum",sel==i0)
            hhat=min(H,key=lambda h:(emp(h,sample),h))
            for k in range(4):
                A=tuple(range(k))
                cand=[g for g in H if trace(g,A)==trace(hhat,A) and exact[g]==opt]
                if not cand: continue
                g=cand[0]
                tail=[a1 for a1 in sample if a1//2>=k]
                D=max(abs(sum(P[a1]*loss(h,a1) for a1 in range(6) if a1//2>=k)
                          -F(sum(loss(h,a1) for a1 in tail),len(sample))) for h in H)
                actual=(exact[hhat]-exact[g])-(emp(hhat,sample)-emp(g,sample))
                check("matched_ERM_tail_debit",0<=exact[hhat]-opt<=actual<=2*D)
                tau=sum(P[a1] for a1 in range(6) if a1//2>=k)
                kobs=len(tail)
                if tau and kobs:
                    Sup=max(abs(sum(P[a1]*loss(h,a1)/tau for a1 in range(6) if a1//2>=k)
                                -emp(h,tail)) for h in H)
                else: Sup=F(0)
                # If tau=0, an impossible sample may have tail observations;
                # test only actual positive-probability samples.
                if prod(P[a1] for a1 in sample)>0:
                    check("conditional_tail_supremum",D<=abs(tau-F(kobs,len(sample)))+F(kobs,len(sample))*Sup)
            for g in H:
                for M in range(1,4):
                    h=next(h for h in H if h[:M]==g[:M])
                    tau=sum(P[2*i]+P[2*i+1] for i in range(M,3))
                    check("actual_proper_prefix_extension",exact[h]-exact[g]<=tau)

# Physical maximum-index law: compare ordered sample products, exact strict
# extra-maximum exchangeability, all tail levels and all potential thresholds.
for w in product(range(3),repeat=4):
    if not any(w): continue
    P=measure(w)
    T=[sum(P[i+1:]) for i in range(4)]
    for m in range(1,5):
        dist=Counter()
        for S in product(range(4),repeat=m):
            dist[max(S)]+=prod(P[i] for i in S)
        check("maximum_distribution_mass",sum(dist.values())==1)
        for j in range(4):
            check("maximum_distribution_CDF",sum(v for i,v in dist.items() if i<=j)==sum(P[:j+1])**m)
        debit=sum(v*T[j] for j,v in dist.items())
        extra=sum(v*P[z] for j,v in dist.items() for z in range(j+1,4))
        check("strict_extra_maximum",debit==extra and debit<=F(1,m+1))
        for u in sorted(set(T+[F(1,4),F(1,2),F(3,4)])):
            tail=sum(v for j,v in dist.items() if T[j]>u)
            check("maximum_upper_tail",tail<=(1-u)**m)
    # Conditional iid law in tail given k: direct all 4^3 tapes.
    m=3
    for A in range(1,4):
        tau=sum(P[A:]); table=Counter()
        for S in product(range(4),repeat=m):
            out=tuple(i for i in S if i>=A)
            table[out]+=prod(P[i] for i in S)
        for out,v in table.items():
            k=len(out)
            formula=F(math.comb(m,k))*(1-tau)**(m-k)*prod(P[i] for i in out)
            check("exact_conditional_tail_IID",v==formula)

# Exact finite proper approximation: actual singleton mixtures and nonzero
# tail obstruction (here all finite tails miss a common final coordinate).
for m in range(2,17):
    zero=(0,)*m
    H=[tuple(int(i==j) for i in range(m)) for j in range(m)]
    mu=[F(1,m)]*m
    for i in range(m):
        check("singleton_uniform_mixture",sum(p for h,p in zip(H,mu) if h[i]!=zero[i])==F(1,m))
    H=[tuple(int(i>=j) for i in range(m)) for j in range(m)]
    for i in range(m):
        check("tail_common_coordinate_guard",H[i][-1]==1)

# General finite obstruction witnesses. The family of all weight-three
# supports in dimension six has inf maximal disagreement exactly 1/2:
# coordinate average =1/2 for every probability, uniform family attains it.
m=6
H=[tuple(int(i in A) for i in range(m)) for A in combinations(range(m),3)]
for shift in range(19):
    nu=measure(tuple(1+(j*j+shift*j+shift)%23 for j in range(len(H))))
    remaining=set(range(len(H))); L=8; chosen=[]
    for step in range(L):
        mass=sum(nu[j] for j in remaining)
        if not mass: break
        bad=[sum(nu[j] for j in remaining if H[j][i]) for i in range(m)]
        check("obstruction_conditional_coordinate_average",sum(bad)==3*mass)
        i=max(range(m),key=lambda j:bad[j])
        check("greedy_actual_elimination",bad[i]>=mass/2)
        chosen.append(i)
        remaining={j for j in remaining if not H[j][i]}
        check("greedy_mass_ledger",sum(nu[j] for j in remaining)<=mass/2)
    Q=tuple(F(chosen.count(i),len(chosen)) for i in range(m))
    badmass=sum(p for h,p in zip(H,nu) if sum(v*a for v,a in zip(Q,h))>=F(1,L))
    check("actual_uniform_witness_mass",badmass>=F(3,4))

# Repeated mixture lower, actual randomized output depending on literal
# ordered training tape, no abstract tail estimates substituted for it.
for M in range(2,5):
    H=[tuple(int(j==i) for j in range(M)) for i in range(M)]
    L=4*M
    P=[F(1)]+[F(0)]*(M-1)
    stages=[]
    for i in range(4):
        p=F(1,2**(i+4)); n=i+2
        old=tuple(P)
        # Actual output distribution under the old law via all n-example tapes.
        # The conditional kernel assigns weights 2,1,...,1, selecting a
        # tape-dependent preferred actual hypothesis.
        nu=[F(0)]*M
        for S in product(range(M),repeat=n):
            mass=prod(old[j] for j in S); pref=(sum((k+1)*j for k,j in enumerate(S))+i)%M
            for j in range(M):nu[j]+=mass*F(1+int(j==pref),M+1)
        check("physical_output_law_mass",sum(nu)==1)
        rem=set(range(M)); selected=[]
        for j in range(L):
            rm=sum(nu[k] for k in rem)
            if not rm: break
            j=max(rem,key=lambda j:nu[j])
            check("singleton_greedy_obstruction",nu[j]>=rm/M)
            rem.remove(j); selected.append(j)
        Q=tuple(F(selected.count(j),len(selected)) for j in range(M))
        bad={j for j in range(M) if Q[j]>=F(1,L)}
        check("mixture_stage_actual_bad_mass",sum(nu[j] for j in bad)>=F(3,4))
        stages.append((p,n,old,Q,bad,i))
        P=[(1-p)*old[j]+p*Q[j] for j in range(M)]
    for a,(p,n,old,Q,bad,i) in enumerate(stages):
        fac=prod(1-t[0] for t in stages[a:])
        qfac=p*prod(1-t[0] for t in stages[a+1:])
        for j in range(M):
            check("physical_mixture_pointwise_old",P[j]>=fac*old[j]>=(1-2*p)*old[j])
            check("physical_mixture_pointwise_new",P[j]>=qfac*Q[j]>=p*Q[j]/2)
        oldevent=F(0); newevent=F(0)
        for S in product(range(M),repeat=n):
            aold=prod(old[j] for j in S); anew=prod(P[j] for j in S)
            pref=(sum((k+1)*j for k,j in enumerate(S))+i)%M
            c=F(len(bad)+int(pref in bad),M+1)
            oldevent+=aold*c; newevent+=anew*c
            check("physical_product_likelihood_domination",anew>=(1-2*p)**n*aold)
        check("physical_event_transfer",newevent>=(1-2*p)**n*oldevent>=(1-2*p)**n*F(3,4))
        for j in bad:
            check("actual_risk_lower",P[j]>=p/(2*L))

print(json.dumps({"checks":dict(sorted(checks.items())),"total":sum(checks.values()),
                  "arithmetic":"exact integer and fractions.Fraction",
                  "scope":"finite controls only; not a proof of infinite topology or asymptotic empirical processes"},sort_keys=True,indent=2))
