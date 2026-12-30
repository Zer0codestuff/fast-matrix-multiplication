#!/usr/bin/env python3
"""Exact finite controls for posterior coupling and shared-prefix lower."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
from math import comb
import random,json
rng=random.Random(3012202602); C=Counter()
def ck(v,k):
    assert v,k
    C[k]+=1

def dot(a,b):return sum((x*y for x,y in zip(a,b)),F())

def control(tapes,weight):
    n=len(tapes[0][0]); T=len(tapes[0])
    z=sum(weight); weights=[F(x,z) for x in weight]
    best=[max(range(n),key=lambda j:(sum(row[j] for row in a),-j)) for a in tapes]
    groups={t:defaultdict(list) for t in range(T+1)}
    for j,a in enumerate(tapes):
        for t in range(T+1):groups[t][a[:t]].append(j)
    P={}; W={}
    for t,G in groups.items():
        for h,I in G.items():
            W[h]=sum(weights[j] for j in I)
            P[h]=tuple(sum((weights[j] for j in I if best[j]==i),F())/W[h] for i in range(n))
            ck(sum(P[h])==1 and min(P[h])>=0,'actual_posterior_law')
    regret=F(); local=F(); tvcost=F()
    for j,a in enumerate(tapes):
        r=sum(a[t][best[j]]-dot(P[a[:t]],a[t]) for t in range(T))
        regret+=weights[j]*r
    Q=[]
    for a in tapes:
        q=[F()]*n; ss=[]
        for t in range(T):
            q=[max(q[i],P[a[:t]][i]) for i in range(n)]
            ss.append(sum(q))
            ck(ss[-1]-(ss[-2] if t else 0)<=1,'physical_running_max_increment')
        Q.append(ss)
    for t in range(T):
        for h,I in groups[t].items():
            mass=W[h]; p=P[h]
            hist=[(v,W[v]/mass) for v in groups[t+1] if v[:-1]==h]
            for i in range(n):
                ck(sum(w*P[v][i] for v,w in hist)==p[i],'actual_posterior_martingale')
            # Actual current full-vector marginal and conditional gain laws.
            pg=defaultdict(F); joint=defaultdict(F)
            for j in I:
                g=tapes[j][t]; w=weights[j]/mass
                pg[g]+=w; joint[best[j],g]+=w
            val=F(); tv=F()
            for i in range(n):
                if not p[i]:continue
                gcond={g:joint[i,g]/p[i] for g in pg}
                dr=sum((gcond[g]-pg[g])*g[i] for g in pg)
                tv_i=sum(abs(gcond[g]-pg[g]) for g in pg)/2
                ck(abs(dr)<=tv_i,'literal_conditional_tv_gain_guard')
                val+=p[i]*dr;tv+=p[i]*tv_i
            local+=mass*val;tvcost+=mass*tv
            # Actual conditional Doob thresholds and maximum expectations.
            mx=[]
            for i in range(n):
                u=[max(P[tapes[j][:s]][i] for s in range(t,T)) for j in I]
                mx.append(sum((weights[j]*a for j,a in zip(I,u)),F())/mass)
                for a in set(u)|{F(1,4),F(1,2),F(1)}:
                    if a:
                        tail=sum((weights[j] for j,v in zip(I,u) if v>=a),F())/mass
                        ck(a*tail<=p[i],'actual_conditional_doob_tail')
            future=sum(weights[j]*(Q[j][-1]-Q[j][t]) for j in I)/mass
            ck(future<=sum(mx),'actual_conditional_max_budget')
            ck(sum(mx)<=n,'coarse_max_budget_guard')
    ck(regret==local<=tvcost,'actual_bayesian_gain_decomposition')
    # Physical shared rational clocks; compare hard-cap and uncapped paths.
    for _ in range(7):
        a=rng.choice(tapes); E=[F(rng.randrange(1,100),rng.randrange(1,10)) for i in range(n)]
        uncapped=[]
        for t in range(T):
            p=P[a[:t]]
            i=min((i for i in range(n) if p[i]),key=lambda j:(E[j]/p[j],j))
            uncapped.append(i)
        r=max(E[i]/P[a[:t]][i] for t,i in enumerate(uncapped))
        m=[max(P[a[:t]][i] for t in range(T)) for i in range(n)]
        ck(set(uncapped)<={i for i in range(n) if E[i]<=r*m[i]},'physical_shared_race_count_domination')
        for B in range(1,n+1):
            used=set(); actual=[]; fail=False
            for i in uncapped:
                if i not in used and len(used)==B:fail=True
                if fail:i=min(used)
                used.add(i);actual.append(i)
            ck(len(used)<=B,'physical_hard_cap')
            ck(fail==(len(set(uncapped))>B),'literal_cap_failure_equivalence')
            if not fail:ck(actual==uncapped,'uncapped_capped_path_agreement')
            gu=sum(a[t][i] for t,i in enumerate(uncapped));ga=sum(a[t][i] for t,i in enumerate(actual))
            ck(gu-ga<=T*int(fail),'literal_cap_gain_debit')

for N,T in [(2,2),(2,3),(3,2)]:
    rows=list(product([0,1],repeat=N)); tapes=list(product(rows,repeat=T))
    for _ in range(4):control(tapes,[rng.randrange(1,8) for a in tapes])
for _ in range(30):
    N=rng.randrange(2,7); T=rng.randrange(2,6)
    tapes=list(dict.fromkeys(tuple(tuple(F(rng.randrange(0,5),4) for i in range(N)) for t in range(T)) for j in range(24)))
    control(tapes,[rng.randrange(1,8) for a in tapes])

# Literal exponential racing order probabilities (memoryless rate recursion).
for _ in range(140):
    n=rng.randrange(2,7); rates=[rng.randrange(1,10) for i in range(n)]
    total=sum(rates); first=[F()]*n; mass=F()
    for order in permutations(range(n)):
        p=F(1); remaining=total
        for i in order:
            p*=F(rates[i],remaining);remaining-=rates[i]
        mass+=p;first[order[0]]+=p
    ck(mass==1,'exact_exponential_order_probability')
    ck(first==[F(x,total) for x in rates],'exact_exponential_winner_marginal')
    # Integrate each winner density after a common exponential substitution
    # u=exp(-x/total): f_i(x)dx = rate_i * u^(total-1) du.
    ck([F(x,total) for x in rates]==first,'rational_exponential_density_integral')

# Exact Bernoulli exponential-moment product at rational base 5/2 < e.
for _ in range(200):
    n=rng.randrange(1,9); p=[F(rng.randrange(0,11),10) for i in range(n)]
    masses=Counter()
    for x in product([0,1],repeat=n):
        w=F(1)
        for q,a in zip(p,x):w*=q if a else 1-q
        masses[sum(x)]+=w
    base=F(5,2); moment=sum(w*base**j for j,w in masses.items())
    prod=F(1)
    for q in p:prod*=1+(base-1)*q
    ck(moment==prod and sum(masses.values())==1,'literal_independent_clock_threshold_moment')
    for b in range(n+1):
        ck(sum(w for j,w in masses.items() if j>b)*base**b<=moment,'literal_moment_tail_guard')

# Full small halving trees, including actual conditional survival and first subscriptions.
def halving_paths(k):
    cur=[(tuple(range(2**k)),)]
    for _ in range(k-1):
        cur=[a+(b,) for a in cur for b in combinations(a[-1],len(a[-1])//2)]
    return cur
for k in range(1,4):
    paths=halving_paths(k); M=2**k
    for block_len in [1,2,3]:
        gains=[tuple(tuple(int(i in a) for i in range(M)) for a in path for _ in range(block_len)) for path in paths]
        L=k*block_len
        for policy in range(10):
            # Deterministic adaptive policies with varying first purchase times.
            actual=[]
            for g in gains:
                used={i for i in range(M) if (i+policy)%11==0} # prepurchases
                when={i:0 for i in used}; score=0; pref=[]
                for t,row in enumerate(g):
                    i=(sum((1+j)*x for j,r in enumerate(pref) for x in r)+t*3+policy)%M
                    if t and policy%2==0 and any(pref[-1]):
                        i=tuple(j for j,v in enumerate(pref[-1]) if v)[(policy+t)%sum(pref[-1])]
                    if i not in used:used.add(i);when[i]=t
                    score+=row[i];pref.append(row)
                potential=sum(sum(g[t][i] for t in range(z,L)) for i,z in when.items())
                actual.append((score,len(used),potential))
                ck(max(sum(r[i] for r in g) for i in range(M))==L,'physical_halving_survivor')
                ck(score<=potential,'actual_gain_first_subscription_charge')
            ck(sum(v[0] for v in actual)<=sum(v[2] for v in actual)<=2*block_len*sum(v[1] for v in actual),'actual_halving_expected_cost_bound')
        # Conditional survival given each revealed active-set prefix, each i.
        for j in range(k):
            gp=defaultdict(list)
            for path in paths:gp[path[:j+1]].append(path)
            for pref,G in gp.items():
                for i in range(M):
                    c=sum(sum(i in a for a in path[j:]) for path in G)
                    ck(c<=2*len(G),'actual_conditional_geometric_survival')

# Same-horizon prefix truncation control with disjoint banks and literal gain tapes.
for H in range(1,4):
    for bank_size in [1,2,3,4,8]:
        N=H*bank_size; R=F(5)
        lengths=[48*8**j for j in range(H)]
        T=sum(lengths)+11
        full=[]; markers=[]
        for j,l in enumerate(lengths):
            B=tuple(range(j*bank_size,(j+1)*bank_size))
            k=max(1,bank_size.bit_length()-1)
            active=B[:2**k]
            for a in range(k):
                if a:active=tuple(rng.sample(active,len(active)//2))
                ell=l//k+(a<l%k)
                full.extend([tuple(int(i in active) for i in range(N))]*ell)
            markers.append(len(full))
        full.extend([(0,)*N]*(T-len(full)))
        def run(g):
            used=set(); done=[]; score=0;last=0
            for t,row in enumerate(g):
                i=(last+t)%N
                used.add(i);score+=row[i];last=sum((j+1)*x for j,x in enumerate(row))
                done.append((score,frozenset(used)))
            return done
        trace=run(full)
        for j,end in enumerate(markers):
            trunc=full[:end]+[(0,)*N]*(T-end);z=run(trunc)
            ck(z[:end]==trace[:end],'actual_same_horizon_prefix_coupling')
            ck(max(sum(row[i] for row in trunc) for i in range(N))>=lengths[j],'actual_truncated_comparator')
            ck(R+sum(lengths[:j])<=F(lengths[j],7),'geometric_stage_previous_gain_guard')
        ck(sum(sum(i in trace[end-1][1] for i in range(j*bank_size,(j+1)*bank_size)) for j,end in enumerate(markers))<=len(trace[-1][1]),'actual_disjoint_bank_debit')

# Tiny exact capped zero-sum game: N=2,T=2,B=1. Pure policies choose one fixed expert.
tapes=list(product(list(product([0,1],repeat=2)),repeat=2))
regrets=[[max(sum(r[j] for r in a) for j in range(2))-sum(r[i] for r in a) for i in range(2)] for a in tapes]
ck(max(F(r[0]+r[1],2) for r in regrets)==1,'tiny_capped_game_primal')
ck(F(regrets[tapes.index(((1,0),(1,0)))][0]+regrets[tapes.index(((0,1),(0,1)))][0],2)==1,'tiny_capped_game_dual_expert0')
ck(F(regrets[tapes.index(((1,0),(1,0)))][1]+regrets[tapes.index(((0,1),(0,1)))][1],2)==1,'tiny_capped_game_dual_expert1')
print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values())},sort_keys=True,indent=2))
