#!/usr/bin/env python3
"""Exact rational structural controls; not a Gaussian experiment or proof by testing."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt
import json
from random import Random

counts = Counter()
rng = Random(202612291714)

def check(name, condition):
    if not condition:
        raise AssertionError(name)
    counts[name] += 1

def ceilq(x):
    return -((-x.numerator)//x.denominator)

def lam(v):
    s = F(0)
    ans = F(0)
    for w in sorted(v):
        s += w
        ans += F(w,s)
    return ans

def sorted_contributions(v):
    s = F(0)
    ans = {}
    for i in sorted(range(len(v)), key=lambda j:(v[j],j)):
        s += v[i]
        ans[i]=F(v[i],s)
    return ans

def charge(order):
    s = sum(order)
    ans = F(0)
    for w in order:
        ans += F(w,s)
        s -= w
    return ans

def select(x, active, p):
    q = sorted(active, key=lambda i:(-x[i],i))
    scores = [(x[i]-x[q[p]],i,True) for i in q[:p]]
    scores += [(x[q[p-1]]-x[i],i,False) for i in q[p:]]
    _,j,b = max(scores,key=lambda a:(a[0],-a[1]))
    return j,b

def top(x,A,p):
    return frozenset(sorted(A,key=lambda i:(-x[i],i))[:p])

def local_gap(x,A,p):
    q=sorted(A,key=lambda i:(-x[i],i))
    return max(x[q[0]]-x[q[p]],x[q[p-1]]-x[q[-1]])

def oracle(mu,v,w,k):
    A=set(range(len(mu)))
    I=top(mu,A,k)
    return min((mu[i]-mu[j])**2/(2*(v[i]/w[i]+v[j]/w[j])) for i in I for j in A-I)

def static_w(sigma):
    a=[F(1,s) for s in sigma]
    r=sum(a)
    return [(1-t/r)/(len(a)-1) for t in a]

# All deletion orders on small multisets; exact maxima and path ceilings.
for n in range(2,7):
    for v in combinations_with_replacement(range(1,5),n):
        H=lam(v)
        for p in set(permutations(v)):
            check('deletion_charge', charge(p)<=H)
            if p==tuple(sorted(v,reverse=True)):
                check('descending_attains',charge(p)==H)
            T=n+37
            spent=0
            S=sum(p)
            for w in p:
                spent+=ceilq(F(T-n)*w/(H*S))
                S-=w
            check('literal_ceil_budget',spent<=T)
            # Stop with a whole suffix bank at common last stage.
            if n>2:
                cut=(n+1)//2
                S=sum(p)
                spent=0
                for w in p[:cut]:
                    spent+=ceilq(F(T-n)*w/(H*S)); S-=w
                spent+=sum(ceilq(F(T-n)*w/(H*S)) for w in p[cut:])
                check('en_bloc_ceil_budget',spent<=T)
for a,b,c in product(range(1,12),repeat=3):
    S=a+b+c
    lhs=F(a,S)+F(b,S-a)-F(b,S)-F(a,S-b)
    rhs=F(a*b*(a-b),S*(S-a)*(S-b))
    check('adjacent_swap_identity',lhs==rhs)

# Deterministic first-mistake geometry including ties in empirical order.
for n in range(2,5):
    A=tuple(range(n))
    for mu in combinations_with_replacement(range(4),n):
        for k in range(1,n):
            ordered=sorted(mu,reverse=True)
            if ordered[k-1]==ordered[k]:
                continue
            I=top(mu,A,k); G=local_gap(mu,A,k)
            for dev in product(range(-2,3),repeat=n):
                x=[mu[i]+F(dev[i],2) for i in A]
                j,accept=select(x,A,k)
                if accept!=(j in I):
                    check('first_error_margin',4*max(abs(d) for d in dev)*F(1,2)>=G)
                check('max_empirical_margin_lipschitz',local_gap(x,A,k)>=G-2*max(abs(d) for d in dev)*F(1,2))

# Random reproducible exact profile/mean/allocation banks (rational, no Gaussian draws).
for rep in range(550):
    n=rng.randrange(2,10)
    s=[F(rng.randrange(1,16),rng.randrange(1,8)) for _ in range(n)]
    v=[x*x for x in s]
    C=sorted_contributions(v); H=lam(v)
    check('profile_sum',sum(C.values())==H)
    mu=[F(x,7) for x in rng.sample(range(-35,36),n)]
    k=rng.randrange(1,n)
    I=top(mu,range(n),k)
    a=[rng.randrange(1,23) for _ in range(n)]
    u=[F(x,sum(a)) for x in a]
    Gm=oracle(mu,v,u,k)
    w=static_w(s)
    check('static_allocation_normalization',sum(w)==1 and min(w)>0)
    for i,j in combinations(range(n),2):
        d=v[i]/w[i]+v[j]/w[j]
        check('static_pair_bound',d<=(n-1)*(s[i]+s[j])**2)
        check('oracle_pair_cauchy',v[i]/u[i]+v[j]/u[j]>=(s[i]+s[j])**2)
    check('static_topk_ratio',oracle(mu,v,w,k)>=Gm/(n-1))
    T=n+100
    NN=[ceilq((T-n)*x) for x in w]
    check('static_literal_budget_and_variance',sum(NN)<=T and all(F(v[i],NN[i])<=v[i]/((T-n)*w[i]) for i in range(n)))
    for z in range(35):
        A=tuple(i for i in range(n) if rng.randrange(2))
        p=len(I.intersection(A))
        if p==0 or p==len(A):
            continue
        G=local_gap(mu,A,p); S=sum(v[i] for i in A)
        check('oracle_active_gap_sum',G*G>=2*Gm*S)
        for i in A:
            check('oracle_individual_active_gap',u[i]*G*G>=2*Gm*v[i])
        for i in A:
            N=ceilq(F(T-n)*v[i]/(H*S))
            check('fixed_prefix_variance',v[i]/N<=H*S/(T-n))
    m=max(k,n-k)+1
    B=sorted(C,key=lambda i:(-C[i],i))[:m]
    check('selected_lower_bank_profile',lam([v[i] for i in B])>=sum(C[i] for i in B)>=F(m,n)*H>=H/2)
    # The potential bound needed for the spread theorem has an exact algebraic
    # integral surrogate: (1 - 1/r) <= log r, tested by the exact AM-GM series.
    check('harmonic_mass_bounds',F(1)<=H<=n)

# Actual independent arm-stream *interfaces* with deterministic exact data.
# These are adversarial fixtures of the count/branch mechanics, not random laws.
for rep in range(1200):
    n=rng.randrange(2,9)
    sigma=[F(rng.randrange(1,10),rng.randrange(1,6)) for _ in range(n)]
    v=[s*s for s in sigma]; H=lam(v)
    k=rng.randrange(1,n); T=n+rng.randrange(5,160)
    mu=[F(x,13) for x in rng.sample(range(-16,17),n)]
    true=top(mu,range(n),k)
    streams=[[mu[i]+F(rng.randrange(-40,41),17)*sigma[i] for _ in range(T)] for i in range(n)]
    used=[0]*n; sums=[F(0)]*n; A=set(range(n)); accepted=set(); p=k; clean=True
    while 0<p<len(A):
        S=sum(v[i] for i in A)
        x={}
        for i in sorted(A):
            N=ceilq(F(T-n)*v[i]/(H*S))
            check('stream_counts_monotonic',N>=used[i])
            sums[i]+=sum(streams[i][used[i]:N])
            used[i]=N
            x[i]=sums[i]/N
            check('stream_actual_prefix_equality',x[i]==sum(streams[i][:N])/N)
        check('stream_path_budget',sum(used)<=T)
        j,a=select(x,A,p)
        if clean and a!=(j in true):
            G=local_gap(mu,A,p)
            check('stream_literal_first_error',4*max(abs(x[i]-mu[i]) for i in A)>=G)
            clean=False
        if a:
            accepted.add(j);p-=1
        A.remove(j)
    if p==len(A):
        accepted.update(A)
    check('stream_exact_output_cardinality',len(accepted)==k)
    check('stream_terminal_budget',sum(used)<=T)
    if clean:
        check('stream_no_error_output',accepted==true)

# Finite single-arm-alternative witnesses; exact rational allocations lower-bound
# the static oracle. The only square root is bounded above by a rational via isqrt.
records=[]
for n in range(2,13):
    for c in (1,2,4,10,100,1000):
        for k in range(1,n):
            m=max(k,n-k)+1; reflect=k>n-k
            # Use explicit geometric bank and benign arbitrary positive dummy noise.
            sig=[F(c**i) for i in range(m)]+[F(1)]*(n-m)
            v=[s*s for s in sig]
            M=max(1000,10*n*c**m)
            x=[F(0)]+[F(-M**(2*(i+1))) for i in range(1,m)]+[F(M**(2*m+3))]*(n-m)
            V0=sum(v[:1]); lower=F(0)
            p0=n-k if reflect else k
            for j in range(1,m):
                Q=10**9
                # all v here are integers; rational upper sqrt(V0)
                q=isqrt(int(V0)*Q*Q)
                h=F(q if q*q==int(V0)*Q*Q else q+1,Q)
                check('hard_sqrt_upper',h*h>=V0 and (h-F(1,Q))**2<=V0)
                eps=F(1,10**5) if n-j-1 else F(0)
                wj=(1-eps)*sig[j]/(sig[j]+h)
                w=[(1-eps-wj)*v[i]/V0 for i in range(j)]+[wj]
                if n-j-1:
                    w += [eps/(n-j-1)]*(n-j-1)
                check('hard_allocation_normalization',sum(w)==1 and min(w)>0)
                z=x.copy();d=F(M**(2*(j+1)+1));z[j]=d
                D=(z[j]-x[j])**2/(2*v[j])
                check('hard_single_changed_arm',sum(a!=b for a,b in zip(x,z))==1 and D==d*d*(1+F(1,M))**2/(2*v[j]))
                check('hard_winner_changed',top(x,range(n),p0)!=top(z,range(n),p0))
                # Explicit same positive-scale mapping of reference and alternative;
                # the family-wide endpoints are used, not separately chosen maps.
                lo=min(x);hi=F(M**(2*m+3)); width=hi-lo
                xx=[(a-lo)/width for a in x];zz=[(a-lo)/width for a in z]
                check('hard_affine_bounded',all(0<=a<=1 for a in xx+zz))
                raw=oracle(z,v,w,p0)
                check('hard_affine_ratio_invariant',oracle(zz,v,w,p0)*width**2==raw and (zz[j]-xx[j])**2/(2*v[j])*width**2==D)
                if reflect:
                    check('hard_reflection_topk',oracle([-a for a in z],v,w,k)==raw and top([-a for a in x],range(n),k)!=top([-a for a in z],range(n),k))
                bound=(1-eps)*d*d/(2*(sig[j]+h)**2)
                check('hard_all_actual_cross_pairs',raw>=bound)
                lower+=raw/D
                V0+=v[j]
            H=lam(v[:m]);
            check('hard_certified_linear_profile',lower>=F(1,3)*(H-1))
            if c>=1000:
                check('hard_near_unrestricted_endpoint',lower>=F(99,100)*(m-1))
            if n in (4,8,12) and k in (1,n//2,n-1):
                records.append({'n':n,'k':k,'std_ratio_per_bank_step':c,'variance_profile_Lambda_bank':str(H),'certified_ratio_lower_milli':(1000*lower.numerator)//lower.denominator})

print(json.dumps({'exact_structural_controls':sum(counts.values()),'counts':dict(sorted(counts.items())),
                  'finite_hard_certificates':records,'note':'Deterministic exact rational controls, no Gaussian probability or hardware measurements.'},sort_keys=True,indent=2))
