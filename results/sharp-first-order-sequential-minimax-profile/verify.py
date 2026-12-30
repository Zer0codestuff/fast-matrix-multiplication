#!/usr/bin/env python3
"""Exact finite controls for the weighted-threshold cover and stopped lower."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from math import factorial, isqrt
import json

checks=Counter()
rng=Random(2612301441)

def test(c, tag):
    assert c, tag
    checks[tag]+=1

# Literal two-choice products with rational, non-Boolean losses. All hypotheses
# and threshold slices are explicitly represented, including positive offsets.
# The same rational loss tape can be inconsistent with a chosen comparator.
def cover_trial(d, T, gamma, s):
    H=tuple(product(range(2),repeat=d))
    whole=frozenset(H)
    tape=[]
    for t in range(T):
        x=rng.randrange(d)
        base=F(rng.randrange(5),8)
        dif=F(rng.randrange(1,9-int(base*8)),8)
        l=[base,base+dif]
        if rng.randrange(2): l.reverse()
        tape.append((x,tuple(l),2**(t+1)))
    h=H[rng.randrange(len(H))]
    r=sum(l[h[x]]-min(l) for x,l,J in tape)
    a=gamma*T+1
    R=r+a+s+d
    lam=F(d)/(2*R)
    def rank(V):
        return sum(len({v[i] for v in V})==2 for i in range(d))
    dp={(whole,F(0)):F(1)}
    for x,l,J in tape:
        nd=defaultdict(F)
        m=min(l)
        for (V,deficit),mass in dp.items():
            labs=sorted({v[x] for v in V})
            p=sum((l[k] for k in labs),F(0))/len(labs)
            f=max(F(0),p-m)
            g=l[h[x]]-m
            now=deficit+max(F(0),f-g)
            eligible=[]
            for j in range(1,J+1):
                th=m+F(j,J)
                if th>1: break
                gap=(p>=th+gamma) if gamma else (p>th)
                if not gap: continue
                W=frozenset(v for v in V if l[v[x]]<=th)
                if W:
                    test(rank(W)<rank(V), "literal_rank_drop")
                    eligible.append(W)
            if h in V:
                good=sum(h in W for W in eligible)
                bad=len(eligible)-good
                test(max(F(0),f-g)<=gamma+F(1,J)+F(good,J),"grid_good_deficit")
                test(F(bad,J)<=g,"grid_bad_threshold")
            test(F(len(eligible),J)<=f,"grid_total_hazard")
            move=lam/J
            stay=1-move*len(eligible)
            test(stay>=1-lam*f>=F(1,2),"seed_stay_guard")
            nd[V,now]+=mass*stay
            for W,n in Counter(eligible).items():
                nd[W,now]+=mass*move*n
        dp=nd
        test(sum(dp.values())==1,"actual_seed_mass")
    prob=sum(w for (V,m),w in dp.items() if m<=a+s+d)
    # e^(-d)>3^(-d), so this checks a rational, slightly weaker consequence.
    test(prob>=(s/(6*R))**d,"actual_weighted_cover_mass")

for d in range(1,4):
    for T in range(1,8):
        for gam in (F(0),F(1,16),F(1,4)):
            for idx in range(3):
                cover_trial(d,T,gam,F(d+idx,1))

# Physical surrogate inequality on mixtures; an improper action can have
# negative envelope-shifted loss, which is clipped only in the expert game.
for m in (F(0),F(1,8),F(1,2),F(7,8),F(1)):
    for p,q in product((F(i,8) for i in range(9)),repeat=2):
        for w in (F(0),F(1,3),F(1,2),F(2,3),F(1)):
            test(w*p+(1-w)*q-m<=w*max(0,p-m)+(1-w)*max(0,q-m),
                 "surrogate_mixture")
            for h in (m,F(1)):
                test(max(0,max(0,p-m)-(h-m))==max(0,p-h),"surrogate_deficit")

# Exact interval upper for exp(x), x rational with |x|<=1: positive series
# with geometric tail, or reciprocal of positive lower series for x<0.
def exp_upper(x):
    y=abs(x)
    n=14
    S=sum((y**k/F(factorial(k)) for k in range(n+1)),F(0))
    if x<0: return 1/S
    return S+y**(n+1)/factorial(n+1)/(1-y/F(n+2))

for lam in (F(i,64) for i in range(1,17)):
    for c in (F(i,64) for i in range(-64,65)):
        z=-lam*c-2*lam*lam*abs(c)
        test(exp_upper(z)<=1-lam*c,"empirical_mgf_pointwise")

# Exact stopped lazy walk: all probability weights stored as integer counts
# with denominator K^s. States freeze on first simultaneous k-count hit.
def stopped(K,k,m):
    tab={(0,0):1}
    Et=F(0)
    for t in range(m):
        nxt=defaultdict(int)
        alive=0
        for (a,b),n in tab.items():
            if min(a,b)>=k:
                nxt[a,b]+=K*n
            else:
                alive+=n
                nxt[a+1,b]+=n
                nxt[a,b+1]+=n
                if K>2: nxt[a,b]+=n*(K-2)
        Et+=F(alive,K**t)
        tab=nxt
        test(sum(tab.values())==K**(t+1),"physical_stopped_mass")
    den=K**m
    out=[]
    for j in range(1,5):
        out.append(F(sum(n*abs(a-b)**j for (a,b),n in tab.items()),den))
    test(all(min(a,b)<=k for a,b in tab),"physical_budget")
    test(out[1]==2*Et/K,"stopped_second_moment")
    test(out[3]<=F(12*m*m,K*K)+F(2*m,K),"stopped_fourth_moment")
    test(out[0]**2*out[3]>=out[1]**3,"moment_interpolation")
    if 4*m<=K*k: test(Et>=F(3*m,4),"stopped_time_guard")

for K in (2,3,4,5,8,13,16,24):
    for k in (1,2,3,4,8,12):
        for m in sorted(set((1,2,K//2,K,min(70,K*k//4),min(70,K*k//2),70))):
            if m>0: stopped(K,k,m)

# Exact cover mass constants and shell count, using exp(-4d(j+1))<2^(-4d(j+1)).
for d in range(1,17):
    for j in range(14):
        sratio=F(1,2**j)
        test((sratio/(6*(1+sratio)))**d>=F(1,2**(4*d*(j+1))),
             "shell_cover_mass_ledger")
# The actual dyadic scales reach [a+d,2(a+d)); finite guards.
for d in range(1,17):
    for a in (F(1),F(3,2),F(7),F(33,2),F(64)):
        for r in (F(0),F(1),F(9),F(47),F(512),F(10**6)):
            R=r+a+d
            s=R; j=0
            while s/2>=a+d: s/=2; j+=1
            test(a+d<=s<2*(a+d),"dyadic_terminal")
            test(2**j*d<=R,"dyadic_length")
# Verify rational comparison used for alpha rounding.
for q in range(1,40):
    for p in range(1,q+1):
        alpha=F(p,q)
        K=max(2,(q+p-1)//p)
        test(alpha/2<=F(1,K)<=alpha,"scale_rounding")
# Doubling budget arithmetic, including exact threshold crossings.
for d in range(1,17):
    for k in range(14):
        budgets=[d*2**i for i in range(k+1)]
        total=sum(budgets[:-1])
        test(budgets[-1]<=2*(total+d),"doubling_largest_budget")
        # geometric square-root ledger with ceil sqrt as rational upper
        ss=sum(isqrt(d*b)+1+d for b in budgets)
        target=16*(isqrt(d*(total+d))+d)
        test(ss<=target,"doubling_geometric_ledger")

# All-profile chain: exact guards for varied monotone staircase dimensions,
# including arbitrarily large dyadic horizons represented by integers.
C0=C1=2**20
for power in (F(0),F(1,4),F(1,2),F(1),F(2),F(3),F(5)):
    for depth in (40,60,90,120,180):
        S=2**depth
        ds=[max(1,2**int(power*j)) for j in range(depth+2)]
        ss=[F(S,2**j) for j in range(depth+2)]
        # P2 = square of the lower surrogate min(gamma*T,sqrt(d*gamma*T)).
        P2=max(min(s*s/16,d*s/4) for s,d in zip(ss,ds))
        ok=[j for j,(s,d) in enumerate(zip(ss,ds)) if d*(j+1)*C0<=s]
        test(ok==list(range(1+max(ok))),"profile_cutoff_initial_segment")
        J=max(ok)
        test(P2*64*C0*(J+2)>=ss[J]**2,"profile_terminal_debit")
        for j in ok:
            sj,dj=ss[j],ds[j]
            test(16*P2>=dj*sj,"profile_scale_charge")
            a=sj/4+1; sp=sj/4
            test(sp>=dj and a+sp+dj<=sj,"profile_cover_deficit_guard")
            test(sp/(6*(S+a+sp+dj))>=F(1,2**(8*(j+1))),"profile_cover_entropy")
        for v in (0,1,2,100,S//2**16,S//2,S):
            live=[j for j in range(1,J+1) if ss[j]>=C1*(v+1)]
            jj=max(live,default=0)
            test(ss[jj]<=max(ss[J],2*C1*(v+1)),"profile_tail_terminal")
            last=F(0)
            for j in range(1,jj+1):
                Aj=64*(ds[j]*(j+1)+v)
                lam2=F(Aj)/ss[j-1]
                test(lam2<=F(1,64),"profile_lambda_guard")
                test(lam2>=2*last,"profile_lambda_geometric")
                last=lam2
        # The exact dyadic product-power example. For p<=1 the fixed
        # first bank supplies the square-root order; for p>1 compare
        # rational powers after clearing the exponent denominator.
        if power<=1: test(P2>=F(S,16),"power_profile_sqrt_lower")
        else:
            den,num=power.denominator,power.numerator
            test((64*P2)**(num+den)>=S**(2*num),"power_profile_exponent_lower")

# Literal rational recurrence rearrangement, not a floating-point regression.
for rho in (F(i,256) for i in range(1,33)):
    for sp in (F(2),F(8),F(57,2),F(200)):
        for Zp in (F(-4),F(0),F(3,2),F(5),F(22)):
            for A in (F(1),F(17,2),F(20)):
                upper=((1+2*rho)*Zp+6*rho*sp+A/rho)/(1-2*rho)
                for gap in (F(0),F(1,3),F(13)):
                    Z=upper-gap
                    test(Z-Zp<=2*rho*(3*sp+Z+Zp)+A/rho,
                         "self_bounding_increment_equivalence")
                    test((1-2*rho)*Z<=(1+2*rho)*Zp+6*rho*sp+A/rho,
                         "self_bounding_rearranged")
for J in range(1,65):
    rhos=[F(1,2**(J-j+4)) for j in range(J)]
    mult=F(1)
    for rho in rhos: mult*=(1+2*rho)/(1-2*rho)
    test(sum(rhos)<F(1,8),"geometric_multiplier_sum")
    test(mult<8,"geometric_multiplier_product")


print(json.dumps({"checks":dict(sorted(checks.items())),"total":sum(checks.values())},
                 sort_keys=True,indent=2))
