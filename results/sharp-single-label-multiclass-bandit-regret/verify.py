#!/usr/bin/env python3
"""Independent exact finite controls; all arithmetic below is integers/Fraction."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
import json
import random

checks=Counter()
records={}
def ck(key,expr):
    assert expr,key
    checks[key]+=1

def add(a,b,q):return a^b if q==4 else (a+b)%q
def mul(a,b,q):
    if q!=4:return a*b%q
    ans=0
    while b:
        if b&1:ans^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return ans
def dot(a,b,q):
    d=0
    for x,y in zip(a,b):d=add(d,mul(x,y,q),q)
    return d

def incidence(q):
    pts=list(product(range(q),repeat=3))
    ctx=[(u,b) for u in pts if any(u) for b in range(q)]
    masks=[]
    for u,b in ctx:
        masks.append(sum((dot(u,t,q)==b)<<i for i,t in enumerate(pts)))
    N=len(pts); C=len(ctx)
    cols=[sum(((mask>>j)&1)<<i for i,mask in enumerate(masks)) for j in range(N)]
    for mask in masks:ck("affine_row_size",mask.bit_count()==q*q)
    for i,A in enumerate(cols):
        ck("affine_hit_density",q*A.bit_count()==C)
        for B in cols[i+1:]:
            ck("negative_covariance_count",(A&B).bit_count()==q*q-1 and q*q*(A&B).bit_count()<C)
    rng=random.Random(920+q)
    for i in range(10):
        w=[Q(rng.randrange(0,5),N) for j in range(N)]
        m=sum(w);b=max(w)
        S=[sum((w[j] for j in range(N) if mask>>j&1),Q(0)) for mask in masks]
        avg=sum(S)/C; var=sum((x-avg)**2 for x in S)/C
        ck("weighted_incidence_mean",avg==m/q)
        ck("weighted_incidence_var",var<=b*m/q)
        # Selector depends on the literal observed incidence score.
        for mode in range(4):
            a=[Q(int(x>=m/q)) for x in S] if mode==0 else [Q(int(x>=2*m/q)) for x in S] if mode==1 else [Q(rng.randrange(0,5),4) for x in S] if mode==2 else [Q(1)]
            if mode==3:a=a*len(S)
            ea=sum(a)/C
            ck("selective_first_moment",sum(x*y for x,y in zip(a,S))/C<=2*m*ea/q+b)
            ck("selective_second_moment",sum(x*y*y for x,y in zip(a,S))/C<=2*m*m*ea/(q*q)+2*b*m/q)
    return masks,N
masks2,N2=incidence(2)
incidence(3)
incidence(4)

# Literal finite class, all label fibers. A binary multiclass tree and a
# bandit exclusion tree use their distinct definitions.
def class_table(k,masks,N):
    rows=[tuple(0 for mask in masks)]
    rows += [tuple(c*((mask>>theta)&1) for mask in masks)
             for theta in range(N) for c in range(1,k+1)]
    H=len(rows);full=(1<<H)-1
    fibers=[[sum((row[x]==a)<<i for i,row in enumerate(rows)) for a in range(k+1)]
            for x in range(len(masks))]
    @lru_cache(None)
    def multi(S,d):
        if S.bit_count()<(1<<d):return False
        if d==0:return True
        for f in fibers:
            if sum(multi(S&A,d-1) for A in f)>=2:return True
        return False
    @lru_cache(None)
    def bandit(S,d):
        if not S:return False
        if d==0:return True
        for f in fibers:
            if all(bandit(S&~A,d-1) for A in f):return True
        return False
    ck("literal_multiclass_dim",multi(full,3) and not multi(full,4))
    ck("literal_bandit_dim_bounds",bandit(full,k) and not bandit(full,k+3))
    db=next(d for d in range(k+2,-1,-1) if bandit(full,d))
    records[f"finite_q2_k{k}_dims"]=[3,db]
    @lru_cache(None)
    def dim(S):
        return next(d for d in range(3,-1,-1) if multi(S,d)) if S else -1
    rng=random.Random(771+k)
    for _ in range(80):
        seq=[rng.randrange(len(masks)) for _ in range(12)]
        for h,row in enumerate(rows):
            S=full;miss=0
            for x in seq:
                ds=[dim(S&A) for A in fibers[x]]
                a=max(range(k+1),key=lambda j:ds[j])
                true=row[x]
                if a!=true:
                    miss+=1
                    ck("soa_drop",ds[true]<dim(S))
                    S&=fibers[x][true]
                ck("soa_actual_hypothesis",bool(S>>h&1))
            ck("finite_cover_overrides",miss<=3)
for k in (2,3,4):class_table(k,masks2,N2)

# Exact wealth drift bounds. Use L0 rational <= ln(2K) and gamma=4 eta K/L0.
# Comparing exponents avoids any floating-point logarithm.
def exp_bounds(x,n=45):
    assert x>=0 and x<n+2
    t=Q(1);s=t
    for j in range(1,n+1):t=t*x/j;s+=t
    tail=t*x/(n+1)/(1-x/(n+2))
    return s,s+tail
for K in (3,4,8,16,32,64,256,1024):
    L0=Q((2*K).bit_length()-1,2)
    for factor in (1,2,4,8,32):
        gamma=Q(1,2*factor);eta=gamma*L0/(4*K)
        assert gamma<=Q(1,2)
        for qy in [Q(j,100) for j in range(101)]+[Q(1,K),Q(1,K*K),eta,eta/4]:
            p=(1-gamma)*qy+gamma/K
            z=eta/p
            ck("positive_propensity",p>=gamma/K and z<=L0/4)
            # If log(1+q_y(e^z-1)) <= eta+2 gamma z, the
            # expected log wealth drift/eta minus p is <=2 gamma.
            xlo,xhi=exp_bounds(z)
            rhs,_=exp_bounds(eta+2*gamma*z)
            ck("wealth_drift_exact_interval",1+qy*(xhi-1)<=rhs)

# Exact simplex probabilities and elementary KL/chi-square bounds.
def probs(k):
    p=[Q(2,5)]+[Q(3,5*k)]*k
    alt=[]
    for c in range(1,k+1):
        alt.append([Q(2,5)]+[Q(1,2) if c==a else Q(1,10*(k-1)) for a in range(1,k+1)])
    return p,alt
for k in range(2,101):
    p,as_=probs(k)
    ck("base_label_simplex",sum(p)==1 and min(p)>0 and p[0]-max(p[1:])>=Q(1,10))
    for c,pp in enumerate(as_,1):
        ck("planted_label_simplex",sum(pp)==1 and min(pp)>0 and min(pp[c]-pp[a] for a in range(k+1) if a!=c)>=Q(1,10))
        for a in range(1,k+1):
            chi=(pp[a]-p[a])**2/(p[a]*(1-p[a]))
            ck("literal_chi_square",chi<= (k if a==c else Q(1,k)))
            if a==c:ck("correct_kl_ratio",pp[a]/p[a]<=2*k and 1-pp[a]<=1-p[a])
            else:ck("wrong_kl_ratios",pp[a]<p[a] and p[a]/pp[a]<=6 and p[a]/(1-p[a])<=Q(1,k))

# Exhaustive finite base-history trees. The pair threshold H is test parameter;
# test both pair and color stopping regimes, including overshoots. Here the
# general proof's bounds apply to any H>1, not only its asymptotic sqrt(q).
def finite_stops(k,H,policy,T=3):
    q=2; N=N2; masks=masks2; C=len(masks); pairs=N*k
    p,alt=probs(k)
    ratio=[[[alt[c][a]/p[a],(1-alt[c][a])/(1-p[a])] for a in range(k+1)] for c in range(k)]
    # States c-major, theta-minor; stop times use 0 for not yet.
    one=tuple(Q(1) for _ in range(pairs))
    zero=tuple(0 for _ in range(pairs))
    colzero=(0,)*k
    Efull=[Q(0)]*pairs;Estop=[Q(0)]*pairs
    Mmean=[Q(0)]*k; Mvar=[Q(0)]*k; Msumcond=[Q(0)]*k
    P1=P2=P01=Cbound=Q(0);W=V=Z=U0=Reg=Q(0)
    total=Q(0);leaves=0;overshoots=0;pair_by_color=0
    maxL=Q(1); maxM=Q(1)
    def choose(x,hist):
        if policy==0:return 1+(x+sum(b for a,b in hist))%k
        if policy==1:return 0 if (x+len(hist))%3 else 1+(x+len(hist))%k
        return 1+(sum(a+b for a,b in hist))%k
    def dfs(t,hist,prob,L,P,pt,ct,CM):
        nonlocal P1,P2,P01,Cbound,W,V,Z,U0,Reg,total,leaves,overshoots,pair_by_color,maxL,maxM
        if t==T:
            leaves+=1;total+=prob
            M=[sum(P[c*N:(c+1)*N])/N for c in range(k)]
            for c in range(k):
                mm=CM[c] if ct[c] else M[c]
                Mmean[c]+=prob*mm;Mvar[c]+=prob*(mm-1)**2
                if ct[c]:Cbound+=prob*mm/k
                maxM=max(maxM,mm)
            for i in range(pairs):
                Efull[i]+=prob*L[i];Estop[i]+=prob*P[i]
                c=i//N
                if pt[i] and (not ct[c] or pt[i]<=ct[c]):
                    P1+=prob*L[i]/pairs;P01+=prob/pairs
                if ct[c] and (not pt[i] or ct[c]<=pt[i]):
                    P2+=prob*L[i]/pairs
                if pt[i]:maxL=max(maxL,P[i])
            return
        S=[[Q(0)]*C for _ in range(k)]
        active=[not pt[i] and not ct[i//N] for i in range(pairs)]
        for c in range(k):
            ww=[L[c*N+j]/N if active[c*N+j] else Q(0) for j in range(N)]
            mass=sum(ww)
            ck("active_pair_and_color_caps",mass<=2 and all(w<=H/N for w in ww))
            for x,mask in enumerate(masks):
                S[c][x]=sum((ww[j] for j in range(N) if mask>>j&1),Q(0))
            ck("literal_color_weight_mean",sum(S[c])/C==mass/q)
        acts=[choose(x,hist) for x in range(C)]
        U0+=prob*Q(sum(a!=0 for a in acts),C)
        vloc=sum((S[a-1][x] if a else Q(0) for x,a in enumerate(acts)),Q(0))/(C*k)
        zloc=sum((sum(S[c][x] for c in range(k)) if a else Q(0) for x,a in enumerate(acts)),Q(0))/(C*k)
        W+=prob*sum((L[i] for i in range(pairs) if active[i]),Q(0))/pairs
        V+=prob*vloc;Z+=prob*zloc
        ck("actual_selective_color_hit",vloc<=4*Q(sum(a!=0 for a in acts),C)/(q*k)+H/N)
        ck("actual_selective_any_hit",zloc<=4*Q(sum(a!=0 for a in acts),C)/q+H/N)
        # Conditional variance derived from literal observable likelihood factor.
        for c in range(k):
            actual=Q(0)
            for x,a in enumerate(acts):
                fac0,fac1=ratio[c][a]
                chi=p[a]*(fac0-1)**2+(1-p[a])*(fac1-1)**2
                ck("likelihood_conditional_mean",p[a]*fac0+(1-p[a])*fac1==1)
                actual+=S[c][x]**2*chi/C
            bound=Q(8*k,q*q)*Q(acts.count(c+1),C)+Q(8,k*q*q)*Q(sum(a!=0 and a!=c+1 for a in acts),C)+4*k*H/(N*q)+4*H/(k*N*q)
            ck("conditional_color_variance_bound",actual<=bound)
            Msumcond[c]+=prob*actual
        for x,a in enumerate(acts):
            mask=masks[x]
            for i in range(pairs):
                c,j=divmod(i,N);hit=bool(mask>>j&1)
                pp=alt[c] if hit else p
                opt=pp[c+1] if hit else pp[0]
                Reg+=prob*L[i]*(opt-pp[a])/(C*pairs)
            for out in (0,1): # 0 = success for ratio index, 1 = miss
                pr=p[a] if out==0 else 1-p[a]
                LL=[];PP=[];PT=list(pt)
                for i in range(pairs):
                    c,j=divmod(i,N)
                    l=L[i]*(ratio[c][a][out] if mask>>j&1 else 1)
                    LL.append(l)
                    if pt[i]:PP.append(P[i])
                    else:
                        PP.append(l)
                        if l>=H:
                            PT[i]=t+1
                            if l>H:overshoots+=1
                CT=list(ct);CC=list(CM)
                for c in range(k):
                    if not ct[c]:
                        mm=sum(PP[c*N:(c+1)*N])/N
                        if mm>=2:
                            CT[c]=t+1;CC[c]=mm
                dfs(t+1,hist+((a,out),),prob*pr/C,tuple(LL),tuple(PP),tuple(PT),tuple(CT),tuple(CC))
    dfs(0,(),Q(1),one,one,zero,colzero,(Q(0),)*k)
    ck("base_tree_probability",total==1)
    for i in range(pairs):
        ck("full_pair_martingale_exact",Efull[i]==1)
        ck("stopped_pair_martingale_exact",Estop[i]==1)
    for c in range(k):
        ck("stopped_color_martingale_exact",Mmean[c]==1)
        ck("martingale_variance_orthogonality",Mvar[c]==Msumcond[c])
    ck("pair_stop_reference_maximal",P01<=1/H)
    ck("planted_color_change_of_measure",P2<=Cbound)
    ck("color_overshoot_second_moment",Cbound<=2*sum(Mvar)/k)
    ck("true_active_hit_global",V<=4*U0/(q*k)+T*H/N)
    ck("true_active_any_global",Z<=4*U0/q+T*H/N)
    ck("literal_planted_regret",Reg>=(W/q-V)/10)
    records[f"stops_k{k}_H{H}_policy{policy}"]={"leaves":leaves,"reference_pair_stop":str(P01),"planted_pair_stop":str(P1),"planted_color_stop":str(P2),"color_change_bound":str(Cbound),"variance_sum":str(sum(Mvar)),"pair_overshoots":overshoots,"largest_stopped_pair":str(maxL),"largest_stopped_color":str(maxM),"actual_regret":str(Reg)}
for k,H,pol in [(2,Q(3,2),1),(3,Q(8),0),(3,Q(3),2)]:finite_stops(k,H,pol)

print(json.dumps({"checks":dict(sorted(checks.items())),"total":sum(checks.values()),"records":records},indent=2,sort_keys=True))
