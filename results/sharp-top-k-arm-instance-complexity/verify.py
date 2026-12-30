#!/usr/bin/env python3
"""Exact certificate controls, not Monte Carlo estimates of rare errors."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations, permutations
from random import Random
import json

C = Counter()
rng = Random(8292026)

def ck(name, value):
    assert value, name
    C[name] += 1

def lg(x):
    """ceil(log_2 x), exact for positive rational x >= 1."""
    x = F(x)
    assert x >= 1
    a,b = x.numerator,x.denominator
    e=max(0,a.bit_length()-b.bit_length())
    return e+(b<<e<a)

def scale(x):
    x=F(x)
    assert 0<x<=1
    j=0
    while x<=F(1,2**(j+1)):
        j+=1
    return j

def bank(p,eta=F(1,128)):
    R=sorted(j for j,v in p.items() if sum(v))
    p={j:p[j] for j in R}
    assert R and all(sum(v[s] for v in p.values()) for s in (0,1))
    tails={j:tuple(sum(p[i][s] for i in R if i>=j) for s in (0,1)) for j in R}
    w={j:4**j*sum(p[j]) for j in R}
    W=sum(w.values())
    U={j:4**j*sum(tails[j]) for j in R}
    Z=sum(U.values())
    eta_r={j:eta*F(U[j],Z) for j in R}
    B={j:[256*max(4**r*lg(F(1+tails[r][1-s],eta_r[r])) for r in R if r<=j)
          for s in (0,1)] for j in R}
    ck("smoothing_norm", W<=Z<=F(4*W,3))
    ck("smoothing_sum", sum(eta_r.values())==eta)
    total=0
    cross=0
    for j in R:
        for r in R:
            if r>j: continue
            ck("smoothing_lower", eta_r[r]>=F(3,4)*eta*F(w[j],W)*F(4**r,4**j))
            # Discrete version of the entropy premium: per-prefix budget
            # 4^r ceil log(1/eta_r) <= 4^j [2 + ceil log(4/(3eta))
            #                                      + ceil log(W/W_j)].
            ck("entropy_prefix",4**r*lg(1/eta_r[r])<=4**j*(2+lg(F(4,3)/eta)+lg(F(W,w[j]))))
        for s in (0,1):
            total+=p[j][s]*B[j][s]
            cross+=p[j][s]*max(4**r*lg(1+tails[r][1-s]) for r in R if r<=j)
            before=0
            for r in R:
                if r>j: break
                ck("monotone_clock", B[r][s]>=before)
                before=B[r][s]
            t0=1<<lg(B[j][s])
            ck("first_budget",B[j][s]<=t0<=2*B[j][s])
            ck("correct_exponent",F(t0,32*4**j)>=8)
    ent=sum(w[j]*lg(F(W,w[j])) for j in R)
    ck("full_cost", total<=256*(cross+ent+W*(2+lg(F(4,3)/eta))))
    # Literal dyadic test schedules; breakpoints include both sides of
    # every activation and an additional eight later dyadic counts.
    E=set()
    for j in R:
        for s in (0,1):
            b=lg(B[j][s])
            E.update(range(max(0,b-2),b+9))
    for e in sorted(E):
        t=1<<e
        for s in (0,1):
            avail=[j for j in R if B[j][s]<=t]
            if not avail: continue
            r=max(avail)
            ck("literal_clock",B[r][s]<=t and all(B[j][s]>t for j in R if j>r))
            for j in R:
                if not p[j][1-s]: continue
                if r<j:
                    ck("earlier_test_tail", F(t,32*4**r)>=lg(F(1+tails[r][1-s],eta_r[r])))
                else:
                    ck("later_test_tail", F(t,8*4**j)>=lg(F(1+tails[j][1-s],eta_r[j])))
    error=F(0)
    for s in (0,1):
        contribution=F(0)
        for r in R:
            contribution += F(2)*eta_r[r]*sum(p[j][1-s] for j in R if j>r)/(1+tails[r][1-s])
            contribution += F(2)*eta_r[r]*p[r][1-s]/(1+tails[r][1-s])
        ck("direction_union",contribution<=4*eta)
        error+=contribution
        ck("candidate_validation_union",sum(2*eta_r[j]/(1+tails[j][1-s]) for j in R)<=2*eta)
    ck("both_sign_union",error<=8*eta)
    return R,B,W,ent,cross

# Exhaust all small signed histograms including empty intermediate scales,
# each sign present somewhere. Then sparse and enormous-scale integer banks.
for raw in product(range(3), repeat=6):
    p={0:raw[:2],1:raw[2:4],2:raw[4:]}
    if not all(sum(v[s] for v in p.values()) for s in (0,1)): continue
    bank(p)
for _ in range(160):
    R=sorted(rng.sample(range(160),rng.randrange(2,11)))
    p={r:tuple(rng.randrange(1<<rng.randrange(1,70)) for s in (0,1)) for r in R}
    if not all(sum(v[s] for v in p.values()) for s in (0,1)): continue
    bank(p,F(1,2**rng.randrange(7,80)))
# Geometric exponential majorants use e^{-x} <= 2^{-x}.
for e in range(1,33):
    # A finite prefix, with tail certified by a geometric comparison;
    # all rational values, no approximation to exponentials.
    partial=sum(F(1,2**(e*2**ell)) for ell in range(9))
    tail=2*F(1,2**(e*2**9))
    ck("doubling_union",partial+tail<=2*F(1,2**e))
for ell in range(1001):
    ck("expectation_series",8*2**ell>=2*ell+1)

def groups(gaps):
    out={}
    for s,x in gaps:
        j=scale(x)
        if j not in out: out[j]=[0,0]
        out[j][s]+=1
    return {j:tuple(v) for j,v in out.items()}

def cross_all(p):
    R=sorted(p)
    M={j:[sum(v[s] for r,v in p.items() if r>=j) for s in (0,1)] for j in range(R[-1]+1)}
    return sum(v[s]*max(4**r*lg(1+M[r][1-s]) for r in range(j+1))
               for j,v in p.items() for s in (0,1))

def ent_ceil(values):
    out=[v for v in values if v]
    T=sum(out)
    return sum(v*lg(F(T,v)) for v in out)

literal_runs=0
for _ in range(350):
    m=rng.randrange(2,18)
    den=2**rng.randrange(3,13)
    mu=sorted((F(rng.randrange(den+1),den) for i in range(m)),reverse=True)
    locs=[j for j in range(1,m) if mu[j-1]>mu[j]]
    if not locs: continue
    k=rng.choice(locs); a=(mu[k-1]+mu[k])/2; g=mu[k-1]-mu[k]
    sgn=[int(i>=k) for i in range(m)]
    Delta=[x-mu[k] if i<k else mu[k-1]-x for i,x in enumerate(mu)]
    d=[abs(x-a) for x in mu]
    for v,z in zip(Delta,d):
        ck("midpoint_gap",z==v-g/2 and v/2<=z<=v)
        ck("midpoint_scale",scale(z)-scale(v) in (0,1))
    p=groups(zip(sgn,Delta)); p2=groups(zip(sgn,d))
    ck("midpoint_cross",cross_all(p2)<=4*cross_all(p))
    old={j:4**j*sum(v) for j,v in p.items()}
    new={j:4**j*sum(v) for j,v in p2.items()}
    ck("midpoint_mass",sum(old.values())<=sum(new.values())<=4*sum(old.values()))
    ck("midpoint_entropy",ent_ceil(list(new.values()))<=4*(ent_ceil(list(old.values()))+5*sum(old.values())))
    # Literal constant rational stream. Every arm receives the actual
    # sample count t; its sufficient statistic sum=t*mu is exact.
    R,B,W,ent,cross=bank(p2)
    for i,x in enumerate(mu):
        j=scale(d[i]); end=lg(B[j][sgn[i]])+1
        found=[]
        for e in range(end+1):
            t=2**e; total=t*x
            signs=[]
            for s in (0,1):
                avail=[r for r in R if B[r][s]<=t]
                if not avail: continue
                r=max(avail)
                if (total>=t*(a+F(1,4*2**r)) if s==0 else total<=t*(a-F(1,4*2**r))):
                    signs.append(s)
            ck("literal_exclusive",len(signs)<=1)
            if signs:
                found=signs
                ck("literal_constant_cost",t<=2*B[j][sgn[i]])
                break
        ck("literal_constant_sign",found==[sgn[i]])
        literal_runs+=1

# Pure endpoint regrouping: original inverse-square mass split over at most
# two adjacent group bins; both ceil-entropy conventions differ by O(H).
def prior_scale(x):
    return scale(x)+(not (F(x).numerator==1 and F(x).denominator&(F(x).denominator-1)==0))
for _ in range(300):
    v=[F(rng.randrange(1,1025),1024) for i in range(rng.randrange(1,27))]
    w=[x**-2 for x in v]; D=[Counter(),Counter()]
    for x,mass in zip(v,w):
        a,b=scale(x),prior_scale(x)
        ck("prior_entropy_endpoint_scale",b-a in (0,1))
        D[0][a]+=mass; D[1][b]+=mass
    # Both original partitions have a common refinement into <=2 children.
    a,b=(ent_ceil(list(z.values())) for z in D)
    ck("prior_entropy_endpoint_mass",sum(D[0].values())==sum(D[1].values())==sum(w))
    ck("prior_entropy_endpoint_bound",abs(a-b)<=2*sum(w))

# Exhaust all wrong candidate sets incl threshold ties; a fixed violating arm
# exists independently of any validation observations.
for m in range(2,6):
    for mu in product(range(4),repeat=m):
        for k in range(1,m):
            order=sorted(range(m),key=lambda i:-mu[i])
            if mu[order[k-1]]==mu[order[k]]: continue
            good=set(order[:k])
            for seq in combinations(range(m),k):
                S=set(seq)
                if S==good: continue
                # Every pair across true top and true bottom is strictly ordered.
                hi=next(iter(good-S)); lo=next(iter(S-good))
                ck("wrong_candidate_strict_pair",mu[hi]>mu[lo])
                for a2 in range(7):
                    witnesses=[i for i in range(m)
                               if (i in S and 2*mu[i]<=a2) or (i not in S and 2*mu[i]>=a2)]
                    ck("wrong_candidate_witness",bool(witnesses) and
                       (2*mu[lo]<=a2 or 2*mu[hi]>=a2))

# Embedded best-one reduction: proper wrong returns are strictly suboptimal
# even when there is a union boundary tie; permuted target rows are uniform.
for n in range(2,6):
    for k in range(1,n):
        nreal=n-k+1
        ndum=k-1
        for real in product(range(3),repeat=nreal):
            if real.count(max(real))>1: continue
            best=real.index(max(real))
            for dummy in product(range(3),repeat=ndum):
                mu=real+dummy
                dummies=set(range(nreal,n)); true_order=sorted(mu,reverse=True)
                for j in range(nreal):
                    if j==best: continue
                    out=dummies|{j}
                    ck("embedded_strict_error",sum(mu[i] for i in out)<sum(true_order[:k]))
        # Exact population of permutations by physical labels.
        counts=Counter(tuple(p) for p in permutations(range(n)))
        ck("uniform_embedding",len(counts)==__import__('math').factorial(n) and all(v==1 for v in counts.values()))

# Independent confidence/capped-attempt debit exact arithmetic.
for j in range(7,72):
    delta=F(1,2**j)
    eta=F(1,128)
    ck("attempt_success",1-8*eta-F(1,8)-F(1,8)>F(1,2))
    seq=[delta/F(2**(i+5)) for i in range(75)]
    ck("attempt_error",delta/2+2*(sum(seq)+seq[-1])<delta)
    ck("attempt_expected_count",sum(F(1,2**i) for i in range(75))+F(1,2**74)==2)

# Side-mixture entropy check in exact discrete ceiling form.
for _ in range(1000):
    a=[rng.randrange(100) for j in range(12)]
    b=[rng.randrange(100) for j in range(12)]
    W=sum(a)+sum(b)
    e=ent_ceil([x+y for x,y in zip(a,b)])
    ea,eb=ent_ceil(a),ent_ceil(b)
    ck("entropy_side_mixture",e<=ea+eb+2*W)
print(json.dumps({"checks":dict(sorted(C.items())),"total_exact_controls":sum(C.values()),
                  "literal_rational_streams":literal_runs,
                  "scope":"integer/rational certificate controls; not reward simulations or hardware timing"},sort_keys=True,indent=2))
