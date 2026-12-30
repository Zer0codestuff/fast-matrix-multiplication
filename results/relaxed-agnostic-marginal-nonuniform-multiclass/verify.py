#!/usr/bin/env python3
"""Exact finite physical controls. No external dependencies."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb, prod
import json, random

counts=Counter()

def ck(ok,key):
    assert ok,key
    counts[key]+=1

@lru_cache(None)
def ds(H):
    """Peel every projected labeling without an actual neighbor."""
    if not H: return 0
    n=len(H[0])
    for d in range(n,0,-1):
        for S in combinations(range(n),d):
            A={tuple(h[i] for i in S) for h in H}
            while A:
                fibers=[Counter(a[:j]+a[j+1:] for a in A) for j in range(d)]
                B={a for a in A if all(fibers[j][a[:j]+a[j+1:]]>=2 for j in range(d))}
                if A==B:
                    return d
                A=B
    return 0

@lru_cache(None)
def orient(H):
    """Assign actual one-inclusion heads by matching required wins."""
    n=len(H[0]); d=ds(H)
    edges=defaultdict(list)
    for i in range(n):
        for h in H: edges[(i,h[:i]+h[i+1:])].append(h)
    head={}
    E={e:tuple(hs) for e,hs in edges.items() if len(hs)>1}
    inc={h:[e for e,hs in E.items() if h in hs] for h in H}
    slots=[(h,i) for h in H for i in range(max(0,len(inc[h])-d))]
    match={}
    def augment(s,seen):
        for e in inc[s[0]]:
            if e in seen: continue
            seen.add(e)
            if e not in match or augment(match[e],seen):
                match[e]=s
                return True
        return False
    for s in slots:
        ck(augment(s,set()),"orientation_actual_capacity_matching")
    for e,hs in edges.items():
        head[e]=match[e][0] if e in match else hs[0]
        ck(head[e] in hs,"orientation_actual_head")
    for h in H:
        loss=sum(head[(i,h[:i]+h[i+1:])]!=h for i in range(n))
        ck(loss<=d,"orientation_actual_outdegree")
    return head

def trace(H,X):
    return tuple(sorted({tuple(h[i] for i in X) for h in H}))

def fiber(H,U,h):
    return tuple(g for g in H if all(g[i]==h[i] for i in U))

def prob(x,p): return prod(p[i] for i in x)

def test_classes():
    rng=random.Random(2437)
    Hs=[
        ((0,0,0),(1,1,1),(2,2,2)),
        tuple(product(range(2),repeat=3)),
        ((0,0,1),(0,1,2),(1,1,1),(2,0,2)),
        ((0,0,0),(0,1,1),(0,2,1),(1,0,1),(2,1,0)),
    ]
    universe=list(product(range(3),repeat=3))
    for j in range(13):
        Hs.append(tuple(sorted(rng.sample(universe,3+j%5))))
    return Hs

def certificate_checks():
    for H in test_classes():
        support=range(3)
        p=(F(1,6),F(1,3),F(1,2))
        for m in (2,3,4):
            a=(m+1)//2; b=m-a
            actual=[F(0)]*len(H)
            average=[F(0)]*len(H)
            bound=F(0)
            for U in product(support,repeat=a):
                for W in product(support,repeat=b+1):
                    pw=prob(U+W,p)
                    D=0
                    unique=tuple(sorted(set(W)))
                    for i,h in enumerate(H):
                        C=trace(fiber(H,U,h),unique)
                        D=max(D,ds(C))
                        hvec=tuple(h[x] for x in unique)
                        heads=orient(C)
                        mistakes=[]
                        for j,x in enumerate(W):
                            if W.count(x)>1:
                                mistakes.append(0)
                                continue
                            k=unique.index(x)
                            e=(k,hvec[:k]+hvec[k+1:])
                            mistakes.append(int(heads[e][k]!=h[x]))
                        ck(sum(mistakes)<=ds(C),"literal_heldout_oig_bound")
                        actual[i]+=pw*mistakes[-1]
                        average[i]+=pw*F(sum(mistakes),b+1)
                    bound+=pw*F(D,b+1)
                    counts["label_free_certificate_integrated_terms"]+=1
            for r,s in zip(actual,average):
                ck(r==s,"iid_exchangeable_actual_heldout_risk")
                ck(r<=bound,"iid_target_risk_le_certificate")

def calibrate_checks():
    for H in test_classes():
        p=(F(1,6),F(1,3),F(1,2))
        for q in (1,2,3):
            Uall=list(product(range(3),repeat=q))
            dis={}
            for U in Uall:
                dis[U]={x for x in range(3) if any(
                    h[x]!=g[x] and all(h[u]==g[u] for u in U)
                    for h in H for g in H)}
            beta=sum(prob(U,p) for U in Uall if not dis[U])
            def passprob(W):
                return sum(prob(U,p) for U in Uall if not(dis[U]&set(W)))
            ck(passprob((0,1,2))==beta,"exhaustion_exact_full_support")
            prev=F(1)
            for wlen in (1,2,3,4):
                moment=F(0)
                for W in product(range(3),repeat=wlen):
                    v=passprob(W)
                    ck(v>=beta,"finite_calibration_never_rejects_exhausted")
                    if wlen>1:
                        ck(v<=passprob(W[:-1]),"common_W_monotone_detection")
                    moment+=prod(p[x] for x in W)*v
                literal=sum(prob(U,p)*(1-sum(p[x] for x in dis[U]))**wlen for U in Uall)
                ck(moment==literal,"finite_W_exact_detection_mixture")
                ck(beta<=moment<=prev,"finite_W_monotone_integrated")
                prev=moment

def clean_subset_checks():
    # Physical joint outcomes (x,y) with comparator h(x)=x.
    cases=[(F(1,2),F(1,12),F(1,6),F(1,4)),
           (F(1,8),F(1,8),F(1,4),F(1,2)),
           (F(3,8),F(1,16),F(1,16),F(1,2))]
    outcomes=((0,0),(0,1),(1,0),(1,1))
    for p in cases:
        tau=p[1]+p[2]; nu=(p[0]/(1-tau),p[3]/(1-tau))
        mu=(p[0]+p[1],p[2]+p[3])
        ck(sum(abs(x-y) for x,y in zip(mu,nu))/2<=tau,"clean_law_TV")
        for N in range(2,7):
            for m in range(1,min(3,N)+1):
                mass=defaultdict(F)
                masks=defaultdict(F)
                for T in product(range(4),repeat=N):
                    weight=prob(T,p)
                    C=[i for i,t in enumerate(T) if t in (0,3)]
                    M=len(C)
                    if M<m: continue
                    masks[M]+=weight
                    for I in combinations(C,m):
                        selected=tuple(outcomes[T[i]][0] for i in I)
                        mass[M,selected]+=weight/comb(M,m)
                        counts["literal_clean_index_subsets"]+=1
                for M,v in masks.items():
                    ck(v==comb(N,M)*(1-tau)**M*tau**(N-M),"clean_count_exact_binomial")
                    for z in product(range(2),repeat=m):
                        ck(mass[M,z]==v*prob(z,nu),"posterior_clean_subset_exact_iid")
                # Entire posterior risk/split identity follows by linearity in z.
                calc=sum(v*F(sum(z),m) for (M,z),v in mass.items())
                ck(calc==sum(masks.values())*nu[1],"posterior_integrated_clean_risk")
    for N in range(4,65):
        for B in range(N//4+1):
            for m in range(1,N//4+1):
                M=N-B
                factors=[F(N-j,M-j) for j in range(m)]
                ck(prod(factors)==F(comb(N,m),comb(M,m)),"posterior_KL_literal_product")
                z=[F(B,N-j) for j in range(m)]
                ck(sum(v/(1-v) for v in z)<=F(3*m*B,N),"posterior_log_KL_rational_majorant")
    for c in (F(1,2),F(1,3),F(1,7)):
        for N in range(8,41):
            for M in range(1,N+1):
                if M<c*N/2: continue
                for s in range(1,min(M,int(c*N/4))+1):
                    ck(F(comb(N,s),comb(M,s))<=(4/c)**s,"dominated_clean_posterior_guard")

def potential_checks():
    rng=random.Random(6492)
    for k in (2,3,4,5):
        for aa in (F(1,16),F(1,32),F(1,64)):
            prior=tuple(F(i,sum(range(1,k+1))) for i in range(1,k+1))
            for _ in range(75):
                T=[[rng.randrange(2) for i in range(k)] for t in range(7)]
                w=list(prior); cumulative=[0]*k; logfactors=F(1)
                for t in T:
                    Z=sum(w)
                    p=sum(wi*li for wi,li in zip(w,t))/Z
                    w=[wi*(1-aa)**li for wi,li in zip(w,t)]
                    cumulative=[a+b for a,b in zip(cumulative,t)]
                    ck(sum(w)==Z*(1-aa*p),"exact_weighted_mistake_potential")
                    logfactors*=1-aa*p
                Z=sum(w)
                ck(logfactors==Z==sum(prior[i]*(1-aa)**cumulative[i] for i in range(k)),"exact_full_validation_normalizer")
                for j in range(1,k+1):
                    for I in combinations(range(k),j):
                        # Jensen in exponentiated exact rational form, uniform posterior.
                        rhs=prod(j*prior[i]*(1-aa)**cumulative[i] for i in I)
                        ck(Z**j>=rhs,"validation_Jensen_exact_product")
    for p in (F(1,2),F(1,3),F(1,5),F(1,10)):
        for L in range(2,8):
            # Degenerate identifier empirical second moment, two real IDs and dummy.
            probs=(p,(1-p)/2,(1-p)/2)
            sj=F(0)
            for T in product(range(3),repeat=L):
                v=[F(T.count(i),L) for i in range(3)]
                sj+=prob(T,probs)*sum((v[i]-probs[i])**2 for i in range(3))
                counts["degenerate_literal_categorical_tapes"]+=1
            ck(sj==(1-sum(x*x for x in probs))/L<=F(1,L),"degenerate_empirical_L2_identity")

def additive_lower_checks():
    for k in (2,3):
        for d in (1,2,3,4):
            H=tuple(product(range(k),repeat=d))
            for j in range(d):
                fibers=defaultdict(list)
                for h in H: fibers[h[:j]+h[j+1:]].append(h[j])
                for A in fibers.values():
                    for predicted in range(k+1):
                        ck(F(A.count(predicted),len(A))<=F(1,2),"pseudo_cube_actual_missing_label")
            for n in (1,3,8):
                mass=F(1,16*d*n)
                ck((1-mass)**n>=F(3,4),"additive_missing_point_tape_probability")
    for k in (2,3,4,7):
        for l in range(k+2):
            p=F(1,k)*sum(int(l==y) for y in range(k))
            ck(p==(F(1,k) if l<k else 0),"outside_uniform_label_accuracy")
            if l<k: ck(p==F(1,k),"finite_alphabet_equal_outside_regret")
    for j in range(1,19):
        p=F(1,2**j); M=16*2**j
        ck(F(3,8)*p-F(1,M)>=F(5,16)*p,"infinite_alphabet_masked_debit")

def parameter_checks():
    for lam in (F(1),F(1,2),F(1,5),F(1,10),F(1,32)):
        a=lam/32
        ck(a/(2*(1-a))<=a,"weight_attenuation_series_ratio")
        for V in (100,1000,10**5,10**8,10**12):
            m=int(a*lam*V/48)
            ck(F(3*m,V)/a<=lam/16,"main_posterior_slack")
            ck(1+a+F(3*m,V)/a<1+lam,"main_full_tau_coefficient")
            if m>=2:
                ck(m>=a*lam*V/96,"main_effective_sample_size")
            for q in (1,2,9,47):
                tau0=F(1,16*q)
                ck(F(1,4)-q*tau0==F(3,16),"near_clean_exhaustion_TV_guard")
                ck(a*lam*V/(128*q)==a*lam*tau0*V/8,"fallback_prior_exponent_identity")
                eta=lam*tau0/32
                ck((1+a)*(tau0+eta)+lam*tau0/4<=(1+lam)*tau0,"fallback_large_tau_margin")

certificate_checks()
calibrate_checks()
clean_subset_checks()
potential_checks()
additive_lower_checks()
parameter_checks()
print(json.dumps({"method":"exact fractions, literal finite traces, physical index subsets, probability identities and parameter guards",
                  "counts":dict(sorted(counts.items())),"total":sum(counts.values()),"status":"PASS"},sort_keys=True,indent=2))
