#!/usr/bin/env python3
"""Exact finite controls for the hidden-support oracle theorem (stdlib only)."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import comb
import json

checks=Counter()
states=Counter()
def check(name, expr):
    assert expr, name
    checks[name]+=1

def bits(mask,n):
    return [i for i in range(n) if mask>>i&1]

def family(n,d,w,b):
    return tuple(sorted({a for a in range(1<<n) if a.bit_count()<=d}|{w,b}))

def loss(h,xs,ys):
    return sum(((h>>x)&1)!=y for x,y in zip(xs,ys))

def canon(p,n,d,w,b=0):
    if p&n: return None
    if p.bit_count()<=d:return p
    if p&w==p and not w&n:return w
    if p&b==p and not b&n:return b
    return None

def physical_dimensions_and_queries():
    for D in range(1,5):
        d=D-1
        u=4;n=u+D;w=((1<<D)-1)<<u
        for b in range(1<<u):
            hs=family(n,d,w,b)
            full=(1<<len(hs))-1
            one=[sum(1<<i for i,h in enumerate(hs) if h>>x&1) for x in range(n)]
            @lru_cache(None)
            def ld(hs_mask):
                if not hs_mask:return -1
                ans=0
                for m in one:
                    l=hs_mask&m;r=hs_mask&~m
                    if l and r:ans=max(ans,1+min(ld(l),ld(r)))
                return ans
            check("physical_littlestone",ld(full)==D)
            vc=0
            for z in range(1<<n):
                yes=len({h&z for h in hs})==(1<<z.bit_count())
                if yes:vc=max(vc,z.bit_count())
                check("physical_vc_trace",not yes or z.bit_count()<=D)
            check("physical_vc_dimension",vc==D)
            for x,m in enumerate(one):
                check("positive_branch_ld",ld(m)<=d)
            for v in product(range(3),repeat=n):
                p=sum(1<<i for i,y in enumerate(v) if y==1)
                neg=sum(1<<i for i,y in enumerate(v) if y==2)
                live=full
                for x,y in enumerate(v):
                    if y==1:live&=one[x]
                    elif y==2:live&=~one[x]
                c=canon(p,neg,d,w,b);c0=canon(p,neg,d,w)
                check("physical_query_realizability",bool(live)==(c is not None))
                check("physical_query_witness",c is None or c in hs and p&c==p and not c&neg)
                check("canonical_threshold",c==c0 or p.bit_count()>=D and p&b==p and not b&neg)
                if p.bit_count()<=d:
                    check("canonical_sparse_answer",c==p==c0)
            for p in range(1<<u):
                if p.bit_count()!=D:continue
                check("anchor_yes_exact", (canon(p,0,d,w,b) is not None)==(p&b==p))
                if p&b==p:
                    for x in range(n):
                        check("physical_anchor_membership", (canon(p|(1<<x),0,d,w,b) is not None)==bool(b>>x&1))
    # Contradictory duplicate labels are impossible in all classes.
    for D in range(1,5):
        for x in range(6):
            check("contradictory_duplicate",canon(1<<x,1<<x,D-1,128,63) is None)

def membership_prob(b,n,p):
    return p**b.bit_count()*(1-p)**(n-b.bit_count())

def conditional_label_prob(b,y,T,p):
    r=(F(1,2)-p)/(1-p)
    ans=F(1)
    for t in range(T):
        if b>>t&1:
            if not (y>>t&1):return F(0)
        else:
            ans*=r if y>>t&1 else (1-r)
    return ans

def exact_posterior():
    n=6;T=4
    for p in (F(1,4),F(1,8),F(1,32)):
        prior=[membership_prob(b,n,p) for b in range(1<<n)]
        check("bernoulli_prior_mass",sum(prior)==1)
        for t in range(T+1):
            for y in range(1<<t):
                weights=[prior[b]*conditional_label_prob(b,y,t,p) for b in range(1<<n)]
                z=sum(weights)
                check("fair_marginal_label_history",z==F(1,2)**t)
                probs=[2*p if i<t and y>>i&1 else F(0) if i<t else p for i in range(n)]
                conditional=[v/z for v in weights]
                for b in range(1<<n):
                    exact=F(1)
                    for i,q in enumerate(probs):exact*=q if b>>i&1 else 1-q
                    check("full_posterior_product",conditional[b]==exact)
                for pos in range(1<<n):
                    if not pos:continue
                    posterior_all=sum(v for b,v in enumerate(conditional) if pos&b==pos)
                    target=F(1)
                    for i in bits(pos,n):target*=probs[i]
                    check("posterior_positive_event",posterior_all==target)
                    check("posterior_query_bound",posterior_all<=(2*p)**pos.bit_count())

def choose_query(t,hist,D,n,seed,post=False):
    # Deterministic adaptive query over past positive labels, current point,
    # unseen active points, and optional negative constraints.
    order=[t]+[j for j in range(len(hist)) if hist[j]]+list(range(t+1,n))+list(range(n))
    if seed%2 and post:
        order=order[1:]+order[:1]
    sel=[]
    for j in order:
        if j not in sel:sel.append(j)
        if len(sel)==D:break
    p=sum(1<<i for i in sel)
    rest=[j for j in range(n) if not p>>j&1]
    neg=1<<rest[(t+seed)%len(rest)] if rest and (t+seed)%3==0 else 0
    return p,neg

def execution(b,n,T,D,y,seed):
    d=D-1;w=((1<<D)-1)<<n
    true_b=b
    found=False;hist=[];preds=[];calls=[];first=None
    def ask(p,neg,t,before):
        nonlocal found,first
        ans=canon(p,neg,d,w,true_b);base=canon(p,neg,d,w)
        calls.append((p,neg,before,t,ans))
        if ans!=base:
            if first is None:first=t
            if ans==true_b:
                found=True
        return ans
    for t in range(T):
        if not found:
            if (t+seed)%2==0 and d:
                ask(1<<t,0,t,True) # literal sparse tie-breaking
            if (t+seed+sum(hist))%3!=1:
                p,neg=choose_query(t,hist,D,n,seed)
                ask(p,neg,t,True)
        if found:
            a=(b>>t)&1
        else:
            a=(sum(hist)+t+seed)&1
        preds.append(a)
        hist.append((y>>t)&1)
        if not found and hist[-1] and (t+seed)%2:
            p,neg=choose_query(t,hist,D,n,seed,True)
            ask(p,neg,t,False)
    mistakes=sum(a!=((y>>t)&1) for t,a in enumerate(preds))
    return mistakes,tuple(calls),tuple(preds),first

def coupled_lower():
    n=6;T=4
    summaries=[]
    for D in (1,2,3,4):
        for p in (F(1,8),F(1,32)):
            for seed in range(3):
                l0=F(0);l1=F(0);lb=F(0);q=F(0);de=F(0);ez=F(0);mass=F(0)
                cache={y:execution(0,n,T,D,y,seed) for y in range(1<<T)}
                for b in range(1<<n):
                    bp=membership_prob(b,n,p)
                    for y in range(1<<T):
                        wt=bp*conditional_label_prob(b,y,T,p)
                        if not wt:continue
                        base=cache[y]
                        act=execution(b,n,T,D,y,seed)
                        basecalls=base[1];actcalls=act[1]
                        # Every first changed literal query must occur on the baseline path.
                        if act[3] is not None:
                            j=next(i for i,c in enumerate(actcalls)
                                   if c[4]!=canon(c[0],c[1],D-1,((1<<D)-1)<<n))
                            check("coupled_first_query_on_baseline",
                                  j<len(basecalls) and actcalls[j][:4]==basecalls[j][:4])
                            check("coupled_identical_prediction_prefix",
                                  act[2][:act[3]]==base[2][:act[3]])
                            de+=wt;ez+=wt*(b&((1<<T)-1)).bit_count()
                        else:
                            check("coupled_no_divergence_literal",base[:3]==act[:3])
                        q+=wt*len(basecalls);l0+=wt*base[0];l1+=wt*act[0]
                        lb+=wt*loss(b,tuple(range(T)),tuple(y>>t&1 for t in range(T)))
                        mass+=wt
                        check("coupled_weight_nonnegative",wt>=0)
                check("coupled_joint_mass",mass==1)
                check("coupled_baseline_fair_loss",l0==F(T,2))
                check("coupled_hidden_comparator_loss",lb==(F(1,2)-p)*T)
                check("coupled_union_bound",de<=q*(2*p)**D)
                check("coupled_bias_accounting",l0-l1<=ez+p*T*de/(1-p))
                zex=ez-p*T*de
                check("coupled_binomial_covariance",zex<=0 or zex*zex<=p*(1-p)*T*de*(1-de))
                # Test the square-root-free form of inequality (8).
                missing=p*T-(1+1/(1-p))*p*T*de-(l1-lb)
                check("coupled_regret_bound",missing<=0 or missing*missing<=p*T*de)
                summaries.append({"D":D,"p":str(p),"seed":seed,"query":str(q),"divergence":str(de),"regret_to_B":str(l1-lb)})
    return summaries

def residual(cs,d):
    return sum(cs)-sum(sorted(cs,reverse=True)[:d])

def trial_numer(cs,c,d):
    # Enumerate actual ordered distinct point identities. Multiplicities are
    # their exact numbers of available past positive time indices.
    avail=[i for i,v in enumerate(cs) if v and i!=c]
    if d==0:return 1
    ans=0
    for inds in permutations(avail,d):
        v=1
        for i in inds:v*=cs[i]
        ans+=v
    return ans

def exact_anchor_counts():
    for m in (3,4,5,6):
        for cs in product(range(3),repeat=m):
            for d in range(0,min(4,m)+1):
                r=residual(cs,d)
                check("residual_nonnegative",r>=0)
                for c in range(m+1):
                    nr=trial_numer(cs,c,d)
                    check("actual_anchor_sampling_numerator",nr>=r**d)
                    upd=list(cs)+([0] if c==m else [])
                    upd[c]+=1
                    inc=residual(upd,d)-r
                    check("actual_residual_increment",inc in (0,1))
                    if d==0:check("zero_anchor_draw",nr==1)
                    if sum(cs)==0 and d:check("empty_anchor_draw",nr==0)

def round_fail(prob,lam):
    k=lam.numerator//lam.denominator
    return (1-prob)**k*(1-(lam-k)*prob)

def exact_adaptive_hazard():
    out=[]
    for T in (5,6,7,8):
        for D in (1,2,3,4):
            d=D-1;m=D+1
            for lam in (F(1,2),F(1),F(3,2),F(2)):
                origin=(0,)*m
                @lru_cache(None)
                def expectation(t,cs):
                    if t==T:return F(residual(cs,d))
                    best=expectation(t+1,cs) # no positive in B
                    for c in range(m):
                        prob=F(trial_numer(cs,c,d),T**d)
                        fail=round_fail(prob,lam)
                        up=list(cs);up[c]+=1;up=tuple(up)
                        val=(1-fail)*residual(up,d)+fail*expectation(t+1,up)
                        best=max(best,val)
                    return best
                er=expectation(0,origin)
                bound=2+2*sum(round_fail(F(j,T)**d,lam)**j for j in range(1,T+1))
                check("adaptive_expected_residual_tree",er<=bound)
                for R in range(1,1+T//2):
                    goal=2*R
                    @lru_cache(None)
                    def chance(t,cs):
                        if residual(cs,d)>=goal:return F(1)
                        if t==T:return F(0)
                        best=chance(t+1,cs)
                        for c in range(m):
                            prob=F(trial_numer(cs,c,d),T**d)
                            f=round_fail(prob,lam)
                            up=list(cs);up[c]+=1;up=tuple(up)
                            best=max(best,f*chance(t+1,up))
                        return best
                    got=chance(0,origin)
                    limit=round_fail(F(R,T)**d,lam)**R
                    check("adaptive_exact_hazard_tree",got<=limit)
                    states["adaptive_failure_dp_states"]+=chance.cache_info().currsize
                states["adaptive_residual_dp_states"]+=expectation.cache_info().currsize
                out.append({"T":T,"D":D,"lambda":str(lam),"max_expected_residual":str(er)})
    return out

def clamp(x):
    return min(F(1),max(F(0),x))

def projection(v,d):
    if d==0:return tuple(F(0) for _ in v)
    z=tuple(clamp(x) for x in v)
    if sum(z)<=d:return z
    br=sorted({F(0)}|{x for x in v if x>=0}|{x-1 for x in v if x>=1})
    for a,b in zip(br,br[1:]):
        s0=sum(clamp(x-a) for x in v);s1=sum(clamp(x-b) for x in v)
        if s0==d:return tuple(clamp(x-a) for x in v)
        if s0>=d>=s1 and s0>s1:
            lam=a+(b-a)*F(s0-d,s0-s1)
            return tuple(clamp(x-lam) for x in v)
    raise AssertionError(("projection root",v,d))

def exact_sparse_projection():
    n=3;T=4
    eta=F(1,2)
    for d in range(n+1):
        qs=[tuple(F(a>>i&1) for i in range(n)) for a in range(1<<n) if a.bit_count()<=d]
        for seq in product(range(2*n),repeat=T):
            z=tuple(F(0) for _ in range(n));gains=[F(0)]*len(qs)
            for t,tag in enumerate(seq,1):
                x=tag//2;s=2*(tag%2)-1
                for j,q in enumerate(qs):
                    gains[j]+=s*(q[x]-z[x])
                    check("literal_sparse_prefix_regret",gains[j]<=F(d,1)/(2*eta)+eta*t/2)
                v=list(z);v[x]+=s*eta
                new=projection(tuple(v),d)
                check("physical_sparse_projection_feasible",all(0<=a<=1 for a in new) and sum(new)<=d)
                for q in qs:
                    check("physical_projection_variational",sum((a-b)*(c-b) for a,b,c in zip(v,new,q))<=0)
                    check("physical_projection_distance",sum((b-c)**2 for b,c in zip(new,q))<=sum((a-c)**2 for a,c in zip(v,q)))
                z=new

def known_opt(xs,ys,n,d,w):
    signed=[0]*n
    for x,y in zip(xs,ys):signed[x]+=2*y-1
    best=sum(ys)-sum(sorted([max(0,s) for s in signed],reverse=True)[:d])
    return min(best,loss(w,xs,ys))

def exact_checkpoint_and_comparator():
    n=4;u=3;w=1<<u;T=4
    for D in (1,2,3,4):
        d=D-1
        base=family(n,d,w,0)
        for xs in product(range(n),repeat=T):
            for ys in product(range(2),repeat=T):
                kl=[known_opt(xs[:j],ys[:j],n,d,w) for j in range(T+1)]
                for j,k in enumerate(kl):
                    check("actual_known_baseline_optimum",k==min(loss(h,xs[:j],ys[:j]) for h in base))
                for b in range(1<<u):
                    bl=[loss(b,xs[:j],ys[:j]) for j in range(T+1)]
                    counts=[0]*u
                    for j in range(T+1):
                        if j:
                            x=xs[j-1];y=ys[j-1]
                            if x<u and b>>x&1 and y:counts[x]+=1
                        top=sorted(bits(b,u),key=lambda i:(-counts[i],i))[:d]
                        sparse=sum(1<<i for i in top)
                        r=sum(counts)-sum(counts[i] for i in top)
                        check("actual_hidden_prefix_comparator",loss(sparse,xs[:j],ys[:j])-bl[j]<=r)
                    for Q in range(T+2):
                        if Q>=T:cps=list(range(1,T+1))
                        else:cps=[j*T//(Q+1) for j in range(1,Q+1)]
                        times=[0]+cps+[T]
                        gap=max(b-a for a,b in zip(times,times[1:]))
                        check("literal_checkpoint_budget",len(cps)<=Q)
                        tau=next((j for j in cps if bl[j]<kl[j]),T)
                        check("literal_checkpoint_prefix_gap",kl[tau]-bl[tau]<=gap)
                        if bl[tau]<kl[tau] and tau in cps:
                            check("strict_erm_hidden_identity",loss(b,xs[:tau],ys[:tau])<min(loss(h,xs[:tau],ys[:tau]) for h in base))

def exact_missing_queries_and_statistical():
    T=7
    for seed in range(9):
        mistakes=F(0);q=F(0)
        for b in range(1<<T):
            prev=0;bad=0;calls=0
            for t in range(T):
                # Grant perfect current membership when queried; no-query
                # decisions depend on past exposed labels only.
                ask=(seed+t+prev)%4==0
                y=b>>t&1
                if ask:pred=y;calls+=1
                else:pred=(seed+prev)%2
                bad+=pred!=y;prev+=y
            wt=F(1,1<<T);mistakes+=wt*bad;q+=wt*calls
        check("literal_missing_call_fair_error",mistakes==(T-q)/2)
    for n in range(1,81):
        den=2**n
        m=sum(comb(n,j)*abs(2*j-n) for j in range(n+1))
        m2=sum(comb(n,j)*(2*j-n)**2 for j in range(n+1))
        m4=sum(comb(n,j)*(2*j-n)**4 for j in range(n+1))
        check("literal_rademacher_second_moment",m2==n*den)
        check("literal_rademacher_fourth_moment",m4<=3*n*n*den)
        check("literal_rademacher_first_moment",288*m*m>=n*den*den)
    for D in range(1,13):
        for Q in (0,1,2,3,10,40,100,1000,10000,10**6):
            lo=0;hi=Q+1
            while hi-lo>1:
                m=(hi+lo)//2
                if m**D>=Q+1:hi=m
                else:lo=m
            root=hi
            check("integer_root_bracket",(root-1)**D<Q+1<=root**D)
            p=F(1,32*root);delta=Q*(2*p)**D
            check("uniform_budget_lower_margin",p<=F(1,32) and delta<=F(1,16))
            z=F(1,2)-(1+1/(1-p))*delta
            check("uniform_bias_margin_exact",z>=0 and z*z>=delta)

def main():
    physical_dimensions_and_queries()
    exact_posterior()
    coupled=coupled_lower()
    exact_anchor_counts()
    hazard=exact_adaptive_hazard()
    exact_sparse_projection()
    exact_checkpoint_and_comparator()
    exact_missing_queries_and_statistical()
    print(json.dumps({"checks":dict(sorted(checks.items())),
                       "total_controls":sum(checks.values()),
                       "evaluated_exact_dp_states":dict(sorted(states.items())),
                       "total_exact_dp_states":sum(states.values()),
                       "coupled_examples":coupled,
                       "adaptive_hazard_examples":hazard},indent=2,sort_keys=True))
if __name__=="__main__":
    main()
