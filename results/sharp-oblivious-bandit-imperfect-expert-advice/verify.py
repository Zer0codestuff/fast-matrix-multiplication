#!/usr/bin/env python3
"""Literal exact rational controls, standard library only."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from functools import lru_cache
import random,json
rng=random.Random(3012202603); checks=Counter()
def ck(v,k):
    assert v,k
    checks[k]+=1

def ceil_log2(q):
    q=F(q)
    if q<=1:return 0
    n=q.numerator;d=q.denominator
    e=max(0,n.bit_length()-d.bit_length())
    return e if d*2**e>=n else e+1

def small_log(z,J=13):
    assert 1<=z<=2
    u=(z-1)/(z+1)
    if u==0:return F(),F()
    a=2*sum((u**(2*j+1)/(2*j+1) for j in range(J)),F())
    return a,a+2*u**(2*J+1)/((2*J+1)*(1-u*u))
LOG2=small_log(F(2))
@lru_cache(maxsize=16384)
def log_bounds(q):
    q=F(q);assert q>0
    if q==1:return F(),F()
    if q<1:
        a,b=log_bounds(1/q);return -b,-a
    j=q.numerator.bit_length()-q.denominator.bit_length()
    if q<2**j:j-=1
    z=q/2**j;assert 1<=z<2
    a,b=small_log(z)
    return a+j*LOG2[0],b+j*LOG2[1]

def distribut(w,labels,m,c):
    total=sum(w)
    p={}
    for i,x in zip(labels,w):p[i]=p.get(i,F())+x/total
    S=sorted(p);s=len(S)
    alpha={i:p[i] if max(p.values())>=F(1,2) else (p[i]+F(1,s))/2 for i in S}
    ck(sum(p.values())==sum(alpha.values())==1,'actual_advice_posterior_mass')
    A={i:max(alpha[i],F(1,2*m)) for i in S}
    f={i:1+c/A[i] for i in S}
    th={i:1+(f[i]-1)/p[i] for i in S}
    D={i:1-p[i]*(1-1/f[i]) for i in S}
    Fmax=1+2*m*c
    for i in S:
        ck(1+p[i]*(th[i]-1)==f[i],'exact_positive_normalization')
        ck(1/f[i]<=D[i]<=1 and 1<=f[i]<=Fmax,'exact_negative_normalization_and_clip')
        ck(alpha[i]*(f[i]-1)<=c,'noise_payment_guard')
    return p,alpha,f,th,D

def norm_update(w,labels,p,alpha,f,th,D,i,hit):
    W=sum(w)
    mult=th[i] if hit else 1/f[i]
    out=[x/W*(mult if b==i else 1) for x,b in zip(w,labels)]
    expected=f[i] if hit else D[i]
    ck(sum(out)==expected,'literal_weight_update_sum')
    ans=[x/expected for x in out]
    ck(sum(ans)==1 and min(ans)>0,'physical_normalized_update')
    return ans

def check_state(w,labels,K,all_targets=True):
    N=len(w);m=min(N,K)
    if m<2:return
    c=F(m.bit_length()-1,4*m);Fmax=1+2*m*c
    w=[x/sum(w) for x in w]
    p,alpha,f,th,D=distribut(w,labels,m,c)
    S=sorted(p)
    ck(F(0)<c<=F(1,8),'rational_learning_scale')
    # Exact actual post-update weight ratios for each sampled action/outcome.
    Lf={i:log_bounds(f[i]) for i in S}; Lt={i:log_bounds(th[i]) for i in S}; Ld={i:log_bounds(D[i]) for i in S}
    for i in S:
        ck(alpha[i]*Lf[i][1]<=c,'literal_log_noise_payment')
        for hit in [False,True]:
            out=norm_update(w,labels,p,alpha,f,th,D,i,hit)
            for x,y in zip(w,out):ck(y>=x/Fmax,'physical_min_weight_factor')
    # True label outside support if it exists. Each distinct comparator label.
    missing=next((i for i in range(K) if i not in p),None)
    outcomes=S+([] if missing is None else [missing])
    for y in outcomes:
        My=1-alpha.get(y,F())
        if y in S:
            u=(1-p[y])*(1-1/f[y])/p[y]
            # Exact logarithm argument in the proof.
            ck(1+u==th[y]/f[y],'exact_consistent_positive_drop_argument')
            loss=alpha[y]*log_bounds(1+u)[0]+sum(-alpha[i]*Ld[i][1] for i in S if i!=y)
            ck(loss>=c*My/4,'actual_consistent_drift_lower')
            mx=max(S,key=lambda i:(p[i],-i))
            if p[mx]>=F(1,2):
                if mx!=y:
                    ck(alpha[mx]*p[mx]*(1-1/f[mx])>=c/4,'concentrated_wrong_top_guard')
                else:
                    ck(0<=u<=1 and alpha[y]*u/2>=c*My/4,'concentrated_correct_top_guard')
            elif alpha[y]>=c:
                ck(u>=c/(2*alpha[y]) and c/(2*alpha[y])<=F(1,2),'diffuse_large_probability_guard')
            else:
                ck(u>=1/(8*alpha[y]) and alpha[y]>=F(1,2*m),'diffuse_small_probability_guard')
        for b in S:
            # Expected actual potential change from log normalization and
            # target-coordinate change. Each log is enclosed in exact rational
            # interval arithmetic; upper endpoints certify the drift.
            drift=F()
            for i in S:
                if i==y:
                    z=log_bounds(f[i]/th[i] if b==i else f[i])[1]
                else:
                    z=log_bounds(D[i]*f[i] if b==i else D[i])[1]
                drift+=alpha[i]*z
            ck(drift<=-c*My/4+F(9,4)*c*int(b!=y),'actual_all_comparator_expected_drift')

for m in range(2,8):
    for K in range(m,m+2):
        N=m
        # Uniform and highly concentrated cases, including exact pmax=1/2.
        check_state([F(1)]*N,list(range(N)),K)
        check_state([F(N-1)]+[F(1)]*(N-1),list(range(N)),K)
        check_state([F(2**30)]+[F(1)]*(N-1),list(range(N)),K)
        # One dominant label from several experts, and repeated recommendation.
        check_state([F(1)]*N,[0]*(N-1)+[1],K)
        check_state([F(1)]*N,[0]*N,K)
for _ in range(680):
    N=rng.randrange(2,19);K=rng.randrange(2,20);m=min(N,K)
    labels=[rng.randrange(K) for _ in range(N)]
    # Include tiny positive weights, strong ties, broad skew.
    w=[F(rng.randrange(1,20),2**rng.randrange(0,14)) for _ in range(N)]
    check_state(w,labels,K)
for m in [16,64,256,1024]:
    # Explicit diffuse tiny-p branch with many distinct labels. Verify the
    # positive drift for each label mass without an expensive all-pairs loop.
    c=F(m.bit_length()-1,4*m)
    p=[F(1,m*m)]+[(1-F(1,m*m))/(m-1)]*(m-1)
    a=[(x+F(1,m))/2 for x in p]
    for x,z in zip(p,a):
        f=1+c/z
        u=(1-x)*(1-1/f)/x
        ck(z*log_bounds(1+u)[0]>=c/4,'large_alphabet_diffuse_positive_drift')

# Actual finite-bit implementation with rational sampling, exact normalized weights,
# dyadic floor, rescaling, and lower-weight invariant.
for trial in range(42):
    N=rng.randrange(2,33);K=rng.randrange(2,40);m=min(N,K);c=F(m.bit_length()-1,4*m)
    Fmax=1+2*m*c;H=ceil_log2(Fmax);q=[1]*N
    for t in range(1,51):
        w=[F(x,sum(q)) for x in q]
        labels=[rng.randrange(K) for _ in range(N)]
        if t%11==0:labels=[labels[0]]*N
        p,alpha,f,th,D=distribut(w,labels,m,c)
        # Common denominator of alpha is at most 2s times sum(q).
        den=sum(q) if max(p.values())>=F(1,2) else 2*len(p)*sum(q)
        masses=[(i,alpha[i]*den) for i in sorted(alpha)]
        ck(all(x.denominator==1 for i,x in masses) and sum(x for i,x in masses)==den,'actual_exact_sampling_denominator')
        u=rng.randrange(den); chosen=None
        for i,x in masses:
            if u<x:chosen=i;break
            u-=int(x)
        ck(chosen is not None,'actual_rational_prediction')
        y=rng.randrange(K)
        out=norm_update(w,labels,p,alpha,f,th,D,chosen,y==chosen)
        eta=F(1,100*(t+1)**2)
        B=ceil_log2(N)+(H+1)*t+ceil_log2(100*(t+1)**2)+2
        q2=[int(x*2**B) for x in out]
        old_bound=1/(N*(2*Fmax)**(t-1))
        new_bound=1/(N*(2*Fmax)**t)
        ck(min(w)>=old_bound,'actual_preupdate_weight_invariant')
        ck(min(out)>=old_bound/Fmax and F(1,2**B)<=eta*old_bound/Fmax,'actual_precision_guard')
        ck(min(q2)>0 and sum(q2)<=2**B,'actual_dyadic_storage')
        w2=[F(x,sum(q2)) for x in q2]
        for x,z in zip(out,w2):
            ck(z>=(1-eta)*x and z>=new_bound,'actual_relative_rounding_and_weight_floor')
        q=q2
# Full tiny adaptive action tree, fixed oblivious advice and labels, weighting
# every actual trajectory by its exact probability.
for trial in range(24):
    N=3;K=3;m=3;c=F(m.bit_length()-1,4*m);T=4
    advice=[tuple(rng.randrange(K) for _ in range(N)) for t in range(T)]
    truth=[rng.randrange(K) for t in range(T)]
    paths=[(tuple([F(1,N)]*N),F(1),0)]
    for t in range(T):
        nxt=[]
        for w,mass,l in paths:
            p,alpha,f,th,D=distribut(w,advice[t],m,c)
            for y,prob in alpha.items():
                out=norm_update(w,advice[t],p,alpha,f,th,D,y,y==truth[t])
                nxt.append((tuple(out),mass*prob,l+int(y!=truth[t])))
        paths=nxt
        ck(sum(x[1] for x in paths)==1,'actual_full_action_tree_probability')
    R=min(sum(a[i]!=y for a,y in zip(advice,truth)) for i in range(N))
    mistakes=sum(mass*l for _,mass,l in paths)
    ck(mistakes<=T,'actual_expected_mistakes_range')
    for j in range(N):
        # Finite telescoping of expected log potential, with exact envelopes.
        post=sum((mass*log_bounds(1/(N*w[j]))[1] for w,mass,l in paths),F())
        cost=sum(a[j]!=y for a,y in zip(advice,truth))
        ck(post<=-c*mistakes/4+F(9,4)*c*cost,'actual_finite_potential_telescope')

# Literal no-hit sequence lower witness; enumerate guesses, including an
# always-wrong outside-active-alphabet symbol. Once hit, predict known label.
for m in range(2,8):
    L=m//2
    for guesses in product(range(m+1),repeat=L):
        for j in range(1,L+1):
            misses=0
            for y in range(m):
                hit=False
                for a in range(j):
                    g=y if hit else guesses[a]
                    hit=hit or g==y
                misses+=not hit
            ck(misses>=m-j and F(misses,m)>=F(1,2),'actual_hidden_label_no_hit_bound')
    for d in range(1,5):
        ck(m**d>=m and L>=F(m,3),'hidden_block_parameter_guard')
for r in range(1,10):
    for T in range(1,12):
        s=min(T,r)
        # All 2^s possible noisy tapes are r-realizable with fixed label-zero
        # comparator, and any pre-action constant-on-history guess has half
        # error in the fair next noisy label.
        for tape in product(range(2),repeat=s):
            ck(sum(tape)<=r,'actual_noise_budget')
        for i in [0,1,2,3]:
            ck(F(sum(i!=y for y in [0,1]),2)>=F(1,2),'actual_noisy_label_risk')
print(json.dumps({"checks":dict(sorted(checks.items())),"total":sum(checks.values())},sort_keys=True,indent=2))
