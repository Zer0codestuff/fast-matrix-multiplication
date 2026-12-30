#!/usr/bin/env python3
"""Exact finite likelihood, overlap, and rate-envelope controls."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, prod, isqrt, lcm
from collections import Counter
import json

C=Counter()
def ck(v,k):
    assert v,k
    C[k]+=1

def laws(p,u,sgn):
    return (1-p,p*(1+sgn*u)/2,p*(1-sgn*u)/2)

def counts_tape(n):
    return [(n-a-b,a,b) for a in range(n+1) for b in range(n-a+1)]
def cp(k,p):
    return F(factorial(sum(k)),prod(factorial(i) for i in k))*prod(x**i for x,i in zip(p,k))

def physical_one_cells():
    for p,B,b in ((F(1,2),F(1,2),F(1,8)),(F(1,4),F(1),F(1,3)),(F(1,64),F(1,8),F(1,64))):
        q=laws(p,0,1)
        for u in (B,b,0):
            for v in (B,b,0):
                for sg in (-1,1):
                    for sh in (-1,1):
                        P=laws(p,u,sg); R=laws(p,v,sh)
                        ck(sum(P[i]*R[i]/q[i] for i in range(3))==1+p*u*v*sg*sh,
                           "actual_ternary_one_cell_likelihood_inner")
                        for n in range(1,5):
                            literal=sum(prod(P[i]*R[i]/q[i] for i in T) for T in product(range(3),repeat=n))
                            ck(literal==(1+p*u*v*sg*sh)**n,"literal_ordered_sample_likelihood_inner")
        for n in range(1,5):
            for u in (B,b):
                P=laws(p,u,1)
                mass=Counter()
                for T in product(range(3),repeat=n):
                    mass[tuple(T.count(i) for i in range(3))]+=prod(P[i] for i in T)
                    C["physical_multinomial_ordered_tapes"]+=1
                for state,qval in mass.items():
                    ck(qval==cp(state,P),"state_multiplicity_physical_probability")

def overlap_checks():
    for N in range(1,41):
        for t in range(N+1):
            dist={j:F(comb(t,j)*comb(N-t,t-j),comb(N,t))
                  for j in range(max(0,2*t-N),t+1)}
            ck(sum(dist.values())==1,"actual_hypergeom_normalization")
            for j in range(t+1):
                moment=sum(v*comb(k,j) for k,v in dist.items() if k>=j)
                formula=F(comb(t,j)**2,comb(N,j))
                ck(moment==formula,"exact_hypergeom_factorial_moment")
                ck(moment<=comb(t,j)*F(t,N)**j,"hypergeom_factorial_bernoulli_majorant")
            for x in (F(1),F(9,8),F(3,2),F(2),F(4)):
                value=sum(v*x**k for k,v in dist.items())
                ck(value<=(1+F(t,N)*(x-1))**t,"exact_hypergeom_MGF_bound")

def mixture_experiment(n,N,t,p,B,b):
    # Enumerate physical ordered datasets via their exact multinomial count states.
    states=counts_tape(n)
    q0=[cp(K,laws(p,0,1)) for K in states]
    pp={sg:[cp(K,laws(p,B,sg)) for K in states] for sg in (-1,1)}
    pb={sg:[cp(K,laws(p,b,sg)) for K in states] for sg in (-1,1)}
    fair=[frozenset(S) for S in combinations(range(N),t)]
    chi={-1:F(0),1:F(0)}; mass={-1:F(0),1:F(0)}
    tv=F(0); refmass=F(0)
    for K in product(range(len(states)),repeat=N+1):
        # K[0] target, K[1:] each physically separate source dataset.
        q=prod(q0[i] for i in K)
        mix={}
        for sg in (-1,1):
            source_sum=F(0)
            for S in fair:
                source_sum+=prod((pp[sg] if i in S else pb[sg])[K[i+1]] for i in range(N))
                C["physical_fixed_count_source_assignments"]+=1
            mix[sg]=pp[sg][K[0]]*source_sum/len(fair)
            mass[sg]+=mix[sg]
            chi[sg]+=mix[sg]**2/q
        tv+=abs(mix[-1]-mix[1])/2
        refmass+=q
        C["actual_complete_joint_mixture_count_cells"]+=1
    ck(mass[-1]==mass[1]==refmass==1,"exact_full_mixture_normalization")
    moment=F(0)
    for S in fair:
        for U in fair:
            M=len(S&U)
            moment+=(1+p*B*B)**(n*M)*(1+p*B*b)**(2*n*(t-M))*(1+p*b*b)**(n*(N-2*t+M))
            C["literal_pair_of_fair_index_sets"]+=1
    moment*=F(1,len(fair)**2)*(1+p*B*B)**n
    ck(chi[-1]==chi[1]==moment,"actual_complete_mixture_overlap_second_moment")
    ck(tv*tv<=moment-1,"actual_two_sign_TV_chi_square")
    c=F(1,1024);s=n*p*B*B; z=n*N*p*b*b
    if max(s,z,F(t*t,N)*s)<=c:
        ck(tv<F(1,4),"literal_small_divergence_testing_guard")
    return tv

def complete_mixtures():
    cases=[(F(1,2),F(1,2),F(1,8)),(F(1,4),F(1),F(1,3)),
           (F(1,128),F(1,8),F(1,64))]
    for p,B,b in cases:
        for n,N in ((1,1),(1,3),(1,5),(2,2),(2,3),(3,2)):
            for t in range(N+1):
                mixture_experiment(n,N,t,p,B,b)

def floor_sqrt_rat(a):
    x=isqrt(a.numerator//a.denominator)
    ck(x*x<=a<(x+1)*(x+1),"exact_integer_fair_count_floor")
    return x

def rpow2(e):
    assert e.denominator==1
    return F(2)**e.numerator

def raised_gap_check(eps2,nt,N,exponent,beta):
    # eps*(nt)^(1/(2-beta)) >= 2^-10*N^exponent, raised to 2D.
    a=1/(2-beta)
    D=lcm(a.denominator,exponent.denominator)
    ck(eps2**D * nt**int(2*D*a) >= F(1,2**20)**D * N**int(2*D*exponent),
       "exact_rational_general_oracle_price_exponent")

def parameter_checks():
    c=F(1,1024)
    for beta in (F(1,4),F(1,2),F(2,3),F(3,4),F(4,5),F(5,6)):
        gamma=beta/(2-beta); kappa=(1-beta)/beta
        # L=n*(N+1)=2^ell and c=2^-10, with exponents integral.
        for ne in (0,1,3,6,9,15,21):
            n=2**ne
            for Ne in range(1,35):
                N=2**Ne-1; L=n*(N+1); ell=ne+Ne
                ep=(ell+10)*gamma; eb=ep*kappa
                if ep.denominator!=1 or eb.denominator!=1: continue
                p=rpow2(-ep); b=rpow2(-eb)
                ck(p**(-1)==2**ep.numerator,"exact_p_power")
                num,den=beta.numerator,beta.denominator
                ck(p**den==(p*b)**num,"literal_Bernstein_noisy_equality")
                ck(L*p*b*b==c,"total_noisy_information_identity")
                for t in sorted({0,1,N//4,N//2,N,floor_sqrt_rat(F(N))}):
                    A=n*max(F(1),F(t*t,N)); r=n*(t+1)
                    for W in (A,F(r)):
                        BB=min(F(1),c/(W*p))
                        ck(b*b<=BB<=1,"fair_bias_Bernstein_guard")
                        ck(W*p*BB<=c,"adaptive_or_oracle_fair_info_guard")
                        ck((p*p*BB)==min(p*p,c*p/W),"literal_squared_minimax_envelope")
                    s=n*p*min(F(1),c/(A*p)); z=n*N*p*b*b
                    ck(max(s,z,F(t*t,N)*s)<=c,"exact_count_chi_square_parameter_guard")
                s=min(n*p,c)
                t=floor_sqrt_rat(c*N/s)
                if 1<=t<=N//2:
                    ck(F(t*t,N)*s<=c,"general_exact_fair_count_info")
                    BB=min(F(1),c/(n*p))
                    exponent=(1-beta)/(2*(2-beta)) if n*p>=c else (1-beta)**2/(2-beta)**2
                    raised_gap_check(p*p*BB,n*(t+1),N,exponent,beta)
                    raised_gap_check(p*p*BB,n*(t+1),N,(1-beta)**2/(2-beta)**2,beta)

def weight_checks():
    # Physical overlap of fair-target sample and all data in the upper bound.
    for N in range(1,41):
        for t in range(N+1):
            rr=F(t+1,N+1)
            a=isqrt(rr.numerator); b=isqrt(rr.denominator)
            if a*a!=rr.numerator or b*b!=rr.denominator: continue
            w=F(a,b)
            for n in (1,3,8):
                r=n*(t+1); L=n*(N+1)
                W=[1+w]*r+[w]*(L-r)
                ck(sum(x*x for x in W)<=4*r,"physical_overlap_squared_weights")
                for p,B,noisy in ((F(1,2),F(3,4),F(1,4)),(F(1,7),F(1,3),F(1,6))):
                    biases=[B]*r+[noisy]*(L-r)
                    mean=sum(x*p*u for x,u in zip(W,biases))
                    var=sum(x*x*(p-p*p*u*u) for x,u in zip(W,biases))
                    ck(var<=4*r*p,"actual_weighted_ternary_variance")
                    ck(mean>=r*p*B,"actual_weighted_mean_fair_block")
                    ck(mean>=w*L*p*min(B,noisy),"actual_weighted_mean_all_block")

physical_one_cells();overlap_checks();complete_mixtures();parameter_checks();weight_checks()
print(json.dumps({"method":"exact physical ternary laws, fixed subset mixture count-cell enumeration, hypergeometric moments, rational envelope and actual overlap-weight variance","counts":dict(sorted(C.items())),"total":sum(C.values()),"status":"PASS"},sort_keys=True,indent=2))
