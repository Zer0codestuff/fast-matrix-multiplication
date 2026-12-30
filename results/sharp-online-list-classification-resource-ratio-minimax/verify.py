#!/usr/bin/env python3
"""Literal exact finite regression checks; standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import comb, factorial
from collections import Counter
import json
import random

rng=random.Random(30122026)
count=Counter()
def ck(v, label):
    assert v, label
    count[label]+=1

def sets(n,k):
    return [tuple(x) for r in range(k+1) for x in combinations(range(n),r)]

def class_tools(H,k,Y):
    H=tuple(H)
    @lru_cache(None)
    def sub(I,x,y):
        return tuple(i for i in I if y in H[i][x])
    @lru_cache(None)
    def rank(I):
        if not I: return -1
        z=0
        for x in range(len(H[0])):
            ch=[sub(I,x,y) for y in range(Y)]
            good=[J for J in ch if J]
            if len(good)<=k: continue
            full=sum(J==I for J in good)
            ck(full<=k,'finite_rank_full_children')
            r=sorted([rank(J) for J in good if J!=I],reverse=True)
            z=max(z,1+r[k-full])
        return z
    def soa(I,x):
        if not I: return ()
        rr=[(rank(sub(I,x,y)),y) for y in range(Y) if sub(I,x,y)]
        return tuple(y for _,y in sorted(rr,key=lambda v:(-v[0],v[1]))[:k])
    return sub,rank,soa

def cover(H,k,Y,seq):
    sub,rank,soa=class_tools(H,k,Y)
    T=len(seq); I=tuple(range(len(H))); d=rank(I)
    ck(0<=d<=T,'class_dimension_guard')
    allJ=sets(T,d)
    predictions=[]
    for J in allJ:
        V=I; ans=[]
        for t,(x,y) in enumerate(seq):
            list_=soa(V,x)
            ck(len(list_)<=k,'actual_list_size')
            if V and y not in list_ and sub(V,x,y):
                ck(rank(sub(V,x,y))<rank(V),'actual_rank_drop')
            ans.append(y in list_)
            if t in J and y not in list_: V=sub(V,x,y)
        predictions.append(ans)
    for h in H:
        hc=[y in h[x] for x,y in seq]
        deficits=[sum(a and not b for a,b in zip(hc,c)) for c in predictions]
        ck(min(deficits)<=d,'actual_best_deficit')
        if not d: continue
        for m in range(1,T//d+1):
            gross=sum((F(1,m**len(J)) for J,deficit in zip(allJ,deficits) if deficit<=d*m),F())
            ck(gross>=1,'actual_fractional_deficit_mass')
            z=sum(F(comb(T,r),m**r) for r in range(d+1))
            ck(gross<=z,'prior_mass_normalization')

for _ in range(175):
    Y=rng.randrange(2,7); k=rng.randrange(1,min(3,Y)+1); X=rng.randrange(2,5)
    opts=sets(Y,k)
    H=tuple(tuple(rng.choice(opts) for _ in range(X)) for _ in range(rng.randrange(2,10)))
    cover(H,k,Y,[(rng.randrange(X),rng.randrange(Y)) for _ in range(7)])
for d,k,B in [(1,1,3),(1,2,3),(2,1,3),(2,2,3),(3,1,3)]:
    # Each group has two independent fresh contexts but a shared block.
    local=[tuple((x,) for x in a) for j in range(B) for a in product(range(j*k,(j+1)*k),repeat=2)]
    H=[sum(q,()) for q in product(local,repeat=d)]
    _,rank,_=class_tools(H,k,B*k)
    ck(rank(tuple(range(len(H))))==d,'actual_hard_class_dimension')
    for _ in range(3):
        cover(H,k,B*k,[(rng.randrange(2*d),rng.randrange(B*k)) for _ in range(6)])

for _ in range(1200):
    Y=rng.randrange(2,9); k=rng.randrange(1,Y+1); L=rng.randrange(k,2*Y+1)
    q=F(L,k)
    acts=[tuple(rng.sample(range(Y),rng.randrange(k+1))) for _ in range(rng.randrange(1,8))]
    w=[rng.randrange(1,9) for a in acts]; w=[F(a,sum(w)) for a in w]
    p=[sum((x for x,a in zip(w,acts) if y in a),F()) for y in range(Y)]
    ck(sum(p)<=k,'physical_weighted_inclusion')
    factors=[1+(q-1)*x for x in p]
    prod=F(1)
    for f in factors:
        ck(1<=f<=q,'mixability_coordinate'); prod*=f
    ck(prod<=q**L,'mixability_budget_product')
    if L>k:
        bank=[F(1,len(acts)) for a in acts]; denom=F(1); loss=[0]*len(acts)
        for t in range(7):
            y=rng.randrange(Y)
            hit=sum((a for a,S in zip(bank,acts) if y in S),F())
            mix=hit+(1-hit)/q
            den=sum((a*(1 if y in S else 1/q) for a,S in zip(bank,acts)),F())
            ck(mix==den,'actual_mix_loss_factor')
            denom*=den
            bank=[a*(1 if y in S else 1/q)/den for a,S in zip(bank,acts)]
            loss=[l+(y not in S) for l,S in zip(loss,acts)]
            ck(sum(bank)==1,'actual_expert_posterior')
        ck(denom==sum((q**(-l)/len(acts) for l in loss),F()),'mix_loss_telescoping')
    # A generic feasible rational marginal vector, literal physical interval sampler.
    z=[F(rng.randrange(0,13),12) for _ in range(Y)]
    if sum(z)>L: z=[x*L/sum(z) for x in z]
    a=[F()]
    for x in z:a.append(a[-1]+x)
    br=sorted({F(0),F(1)}|{x-x.numerator//x.denominator for x in a})
    observed=[F()]*Y
    for lo,hi in zip(br,br[1:]):
        U=(lo+hi)/2
        act=[]
        for j in range(L):
            act.extend(i for i in range(Y) if a[i]<=U+j<a[i+1])
        ck(len(act)==len(set(act))<=L,'physical_list_sampler')
        for i in act:observed[i]+=hi-lo
    ck(observed==z,'physical_exact_marginals')

for _ in range(900):
    Y=rng.randrange(2,8); k=rng.randrange(1,Y+1); L=rng.randrange(k,2*Y+1)
    w=[rng.randrange(1,9) for _ in range(Y)]
    p=[F(x,sum(w)) for x in w]
    A=tuple(sorted(range(Y),key=lambda j:(-p[j],j))[:k])
    B=tuple(sorted(range(Y),key=lambda j:(-p[j],j))[:L])
    star=sum(p[i] for i in A)
    beta=sum(p[i] for i in B)-star
    delta=F(L-k,k)
    for D in sets(Y,k):
        gap=star-sum(p[i] for i in D)
        v=sum(p[i] for i in D if i not in A)
        u=sum(p[i] for i in A if i not in D)
        raw=[int(i in D)-int(i in A) for i in range(Y)]
        ck(gap>=0 and beta>=0,'dual_top_list_optimal')
        ck(u-v==gap and sum(p[i]*raw[i]**2 for i in range(Y))==u+v,'actual_difference_identity')
        if 0<delta<1:
            ck(beta>=delta*v and u+v<=gap+2*beta/delta,'resource_variance_debit')
        ck(sum(p[i]*(raw[i]+gap)**2 for i in range(Y))<=u+v<=1,'physical_centered_variance')

def exp_bounds(x,N=25):
    assert abs(x)<=1
    s=sum((x**j/factorial(j) for j in range(N+1)),F())
    r=2*abs(x)**(N+1)/factorial(N+1)
    return s-r,s+r
for i in range(-120,121):
    x=F(i,240)
    ck(exp_bounds(x)[1]<=1+x+x*x,'scalar_centered_exponential_guard')
    if abs(x)<=F(1,4):
        ck(exp_bounds(x-x*x)[1]<=1+x,'scalar_observed_exponential_guard')

for T in [1,3,7,16,63,257,1024,10001]:
    for d in [1,max(1,T//4),T]:
        for delta in [F(1,100),F(1,7),F(1,2),F(9,10)]:
            x=F(T,d)*delta**2
            if x<=1:continue
            JB=0
            while 2**JB<x:JB+=1
            base=F(d)/delta
            for z in range(0,101):
                B=F(z*T,100)
                b=0
                while b<JB and B>2**b*base:b+=1
                s0=F(T) if b==JB else F(2**b*d)/delta**2
                ck(d<=s0<=T and s0<=F(2**b*d)/delta**2,'band_initial_scale')
                if b<JB:ck(B/delta<=s0,'band_local_variance')
                if b:ck(B>2**(b-1)*base,'band_offset_lower')
# Integer upper surrogate for the exact analytic chaining scale/offset estimates.
for s0 in [1,2,3,7,19,64,1000,2**20,2**40]:
    for a0 in [1,2,7,20,37,1000]:
        from math import isqrt
        R0=isqrt(s0*a0)+1+a0
        J=0
        while F(s0,4**(J+1))>=R0:J+=1
        ck(F(s0,4**J)<=4*R0,'chain_terminal_guard')
        for j in range(J+1):
            sj=F(s0,4**j); aj=a0*(1+j)
            r=isqrt(s0*aj)+1+aj
            ck(r<=R0*(j+1),'chain_growth_guard')
            if aj*16>=s0:
                ck(F(s0,2)+4*aj<=12*aj,'clipped_lambda_guard')
            else:
                ck(sj<=s0,'unclipped_scale_guard')
for a in [1,2,7,31,100,1001]:
    for b in range(20):
        u=2**b
        # sqrt(u*a)-u/2 <= a/2, by (u+a)^2 >= 4ua.
        ck((u+a)**2>=4*u*a,'offset_quadratic_young')

for k in range(1,5):
    for L in range(k,5*k+1):
        q=F(L,k); P=((4*q).numerator+(4*q).denominator-1)//(4*q).denominator+1
        ck(P-1>=4*q,'stage_ratio_guard')
        for n in [1,2,7,20,100,1024]:
            m=0
            while sum(P**j for j in range(m+2))<=n:m+=1
            N=P**m
            S=rng.sample(range(N+37),N)
            seq=[(b,rng.randrange(k)) for b in S]
            for j in range(1,m+1):
                prev=len(S); S=rng.sample(S,prev//P)
                gain=sum((q/(prev-t) for t in range(len(S))),F())
                ck(gain<=q/(P-1)<=F(1,4),'physical_nested_stage_conditioning')
                seq.extend((b,rng.randrange(k)) for b in S)
            c=Counter(b for b,_ in seq)
            ck(max(c.values())==m+1 and len(seq)<=n,'physical_stage_comparator')
            ck(n<2*P**(m+1),'stage_log_guard')

for n in range(1,129):
    mass=2**n
    vals=[(2*j-n,comb(n,j)) for j in range(n+1)]
    a=sum(abs(x)*w for x,w in vals)
    s2=sum(x*x*w for x,w in vals)
    s4=sum(x**4*w for x,w in vals)
    ck(s2==n*mass and s4==(3*n*n-2*n)*mass,'walk_exact_moments')
    ck(3*a*a>=n*mass**2,'walk_Holder_lower')
    for den in [2,3,4,8,16,32]:
        delta=F(1,den)
        if 12*delta*delta*n<=1:
            R=F(a,2*mass)-delta*n/2
            ck(R>=0 and 48*R*R>=n,'small_resource_walk_regret')

for n in range(1,19):
    for M in range(2,8):
        den=M**n
        weights=[comb(n,s)*(M-1)**(n-s) for s in range(n+1)]
        for t in range(n+2):
            u=sum(weights[t:])
            joint=0
            for s in range(t,n+1):
                for r in range(t,n-s+1):
                    joint+=comb(n,s)*comb(n-s,r)*(M-2)**(n-s-r)
            ck(joint*den<=u*u,'multinomial_pair_tail_negative')
            EZ=F(M*u,den); EZ2=EZ+F(M*(M-1)*joint,den)
            ck(EZ2<=EZ+EZ**2,'occupancy_second_moment')

for M in [2,3,5,7]:
    for mu in [16,64,256]:
        n=M*mu; p=F(1,M)
        for a in [1,mu//8,mu//4]:
            pp=p+F(2*a,n)
            ck(0<p<pp<1,'tilt_probability_guard')
            for K in range(mu+a,mu+3*a+1):
                # Exact algebra after the two elementary logarithm bounds.
                lb=2*a*(F(n-K,n)*(1/(1-p))-F(K,mu))
                ck(lb==-F(2*a*(K-mu),mu)/(1-p) and lb>=-F(12*a*a,mu),'tilted_likelihood_linear_bound')
                # Actual rational likelihood ratio compared to a rational lower
                # bound on exp(the log lower bound): exp(-w) >= (1-w/N)^N.
                ratio=(p/pp)**K*((1-p)/(1-pp))**(n-K)
                N=32
                if -lb<N:
                    ck(ratio>=(1+lb/N)**N,'actual_tilted_likelihood_ratio')

print(json.dumps({"checks":dict(sorted(count.items())),"total":sum(count.values())},sort_keys=True,indent=2))
