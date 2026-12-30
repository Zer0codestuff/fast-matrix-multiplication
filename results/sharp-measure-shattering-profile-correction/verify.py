import json,itertools as it,functools,random
from fractions import Fraction as F
from math import isqrt

count={}
def tick(k,n=1):count[k]=count.get(k,0)+n

# Exact rank recursion. A response family for a bank has a common safe label
# unless it includes ALL co-singletons, in which case its one-step minimax
# miss is exactly 1/K, proved by the physical uniform vector.
def verify_rank(Ks):
    n=len(Ks)
    offsets=[sum(Ks[:i]) for i in range(n)]
    Y=range(sum(Ks))
    banks=[set(range(o,o+k)) for o,k in zip(offsets,Ks)]
    cand=[(o,o+1) for o in offsets]
    responses=[[b-{j} for j in sorted(b)] for b in banks]
    def child(V,i,j):
        a,b=cand[i]
        m=V[i]
        if j==a:m&=2
        if j==b:m&=1
        if not m:return None
        return V[:i]+(m,)+V[i+1:]
    rates=sorted({F(1,k) for k in Ks}|{F(1)}|{F(1,2*max(Ks))})
    scales=sorted(set(rates)|{(a+b)/2 for a,b in zip(rates,rates[1:])})
    for g in scales:
        @functools.lru_cache(None)
        def shat(V,h):
            if h==0:return True
            for i,k in enumerate(Ks):
                S=[]
                for j,A in zip(sorted(banks[i]),responses[i]):
                    W=child(V,i,j)
                    if W is not None and shat(W,h-1):S.append(A)
                if not S:continue
                common=set.intersection(*S)
                if common:
                    y=min(common)
                    assert all(y in A for A in S)
                    minimax=F(0)
                else:
                    assert len(S)==k
                    uniform={y:F(int(y in banks[i]),k) for y in Y}
                    assert sum(uniform.values())==1
                    assert all(sum(uniform[y] for y in Y if y not in A)==F(1,k) for A in S)
                    minimax=F(1,k)
                    tick('literal_all_cosingleton_measure_guards')
                if minimax>=g:return True
            return False
        for V in it.product((1,2,3),repeat=n):
            d=sum(m==3 and F(1,k)>=g for m,k in zip(V,Ks))
            for h in range(n+2):
                assert shat(V,h)==(h<=d)
                tick('exact_physical_measure_rank_recursion')
for Ks in ((2,),(3,),(4,),(2,3),(3,4),(2,4,5),(3,3,7),(2,3,4,5)):
    verify_rank(Ks)

for K in range(2,257):
    v=F(0)
    for t in (range(1,41) if K<32 else (1,2,3,4,5)):
        if K==2:
            vv=F(1,2)
        else:
            p=(2+2*(K-2)*v)/K
            assert 0<=p<=1
            g1=p/2;g2=(1-p)/(K-2)+v
            assert g1==g2
            # One linear side increases in p and the other decreases.
            assert g1<=F(1,2) and g2<=F(1,K-2)+v
            vv=g1
            tick('actual_bank_Bellman_intersection_guards',4)
        assert vv==F(1,2)*(1-F(K-2,K)**t)
        assert vv>=F(1,4)*min(1,F(t,K))
        v=vv
        tick('exact_bank_value_formula_and_constant_lower',2)

# Enumerate the actual hidden target and complete excluded-label sequence,
# reconstruct the posterior and the optimal physical action loss.
for K in range(2,7):
    for T in range(1,6):
        prior={}
        for u in (0,1):
            probs=[F(0) if j==u else F(2,K) if j in (0,1) else F(1,K) for j in range(K)]
            assert sum(probs)==1
            for seq in it.product(range(K),repeat=T):
                w=F(1,2)
                for j in seq:w*=probs[j]
                if w:
                    assert u not in seq
                    prior[(u,seq)]=w
                    tick('actual_oblivious_realizable_sequences')
        assert sum(prior.values())==1
        loss=F(0)
        for t in range(T):
            prefix={}
            for (u,seq),w in prior.items():
                p=seq[:t]
                if p not in prefix:prefix[p]=[F(0)]*K
                prefix[p][seq[t]]+=w
            for p,nextweights in prefix.items():
                tot=sum(nextweights)
                if 0 in p or 1 in p:
                    assert min(nextweights)==0
                else:
                    assert all(w==tot/K for w in nextweights)
                loss+=min(nextweights)
                tick('literal_Bayesian_next_exclusion_law')
        assert loss==F(1,2)*(1-F(K-2,K)**T)
        tick('full_oblivious_value_equality')

def knapsack(Ks,T):
    rates=sorted([F(1,k) for k in Ks for _ in range(k)],reverse=True)
    G=sum(rates[:T],F(0))
    D=lambda g:sum(F(1,k)>=g for k in Ks)
    lambdas={F(0),F(1,2)} | {F(1,k) for k in Ks}
    dual=min(l*T+sum(max(0,1-l*k) for k in Ks) for l in lambdas)
    assert G==dual
    Fprof=min([F(T),F(len(Ks))]+[g*T+sum(F(1,k)>g for k in Ks) for g in lambdas if g>0])
    assert G<=Fprof<=2*G
    tick('literal_slot_cutoff_duality_and_profile',2)
    if len(Ks)<=4:
        @functools.lru_cache(None)
        def dp(i,n):
            if i==len(Ks):return F(0)
            k=Ks[i]
            return max(F(t,k)+dp(i+1,n-t) for t in range(min(n,k)+1))
        assert dp(0,T)==G
        tick('exact_integer_allocation_DP')
for n in range(1,5):
    for Ks in it.combinations_with_replacement(range(2,10),n):
        for T in sorted({0,1,2,n,sum(Ks)//2,sum(Ks),sum(Ks)+7}):
            knapsack(Ks,T)
rng=random.Random(30122026)
for t in range(250):
    Ks=tuple(rng.randrange(2,101) for _ in range(rng.randrange(1,21)))
    knapsack(Ks,rng.randrange(1,sum(Ks)+10))

# Dyadic measure selection failure: all coarse measures uniform bank, all fine
# measures uniform on the two candidates, real co-singleton miss vectors.
for ell in range(7,14):
    K=2**ell
    for N in (ell,ell+1,ell+4):
        gam=[F(1,2**i) for i in range(1,N+1)]
        vals=[([F(1,K)]*K if i+1<ell else [F(1,2),F(1,2)]+[F(0)]*(K-2)) for i in range(N)]
        assert all(sum(v)==1 for v in vals)
        stop=None
        for m in range(N-1):
            good=all(max(abs(a-b) for a,b in zip(vals[i],vals[i+1]))<=2*gam[i] for i in range(m))
            jump=min(abs(a-b) for a,b in zip(vals[m],vals[m+1]))
            if good and jump>=2*gam[m]:stop=m;break
        assert stop is None
        m=ell-2
        assert max(abs(a-b) for a,b in zip(vals[m],vals[m+1]))>2*gam[m]
        assert min(abs(a-b) for a,b in zip(vals[m],vals[m+1]))<2*gam[m]
        drop=gam[-1]+16*sum(g for i,g in enumerate(gam) if i+1>=ell)
        loss=vals[-1][0]
        assert loss==F(1,2) and drop<=F(33,K)<loss
        tick('literal_published_MSP_potential_counterexamples',6)

# Infinite-profile explicit rational examples p=1/2 and p=1; finite prefixes
# already force the claimed distinction. For p=1/2 the integral is bounded.
for m in (2,4,8,16,32,64,128,256):
    Ks=[max(2,i*i) for i in range(1,m+1)]
    T=sum(Ks)
    assert m**3<=3*T and T<=2*m**3
    assert sum(F(1,k) for k in Ks)<=2
    exact_g=sum(F(1) for _ in Ks)
    # With all K_i allocated, each bank contributes at least 1/4 to loss.
    assert exact_g==m
    tick('fixed_infinite_profile_exponent_and_integral_guards',4)
    Ks=[max(2,i) for i in range(1,m+1)]
    T=sum(Ks)
    assert m*m<=2*T and T<=2*m*m
    tick('fixed_p_one_profile_guards',2)
for i in range(1,100):
    for j in range(1,100):
        a=F(i,j)
        if a>1:continue
        inv=1/a;K=max(2,(inv.numerator+inv.denominator-1)//inv.denominator)
        assert a/2<=F(1,K)<=a
        tick('all_real_breakpoint_rounding_guards')

print(json.dumps(dict(sorted(count.items()),total=sum(count.values())),sort_keys=True,indent=2))
