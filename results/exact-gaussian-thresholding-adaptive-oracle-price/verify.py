#!/usr/bin/env python3
"""Exact rational structural controls, not probability simulations."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
import json
from functools import lru_cache

rng=Random(202612291750); C=Counter()
def ck(k,a):
    if not a: raise AssertionError(k)
    C[k]+=1

def sgn(x):return 1 if x>=0 else -1

def fp(y):return y-2+1/y

def fm(y):
    if y<=1:return y+2+1/y
    if y<=2:return F(4)
    return y+4/y

def lam(n):return F(4*n,(n+1)**2)

def V(s):return sum(abs(x) for x in s)-2*min(abs(x) for x in s)

def sqrt_range(x):
    x=F(x);S=10**11;q=isqrt(x.numerator*S*S//x.denominator)
    return F(q,S),F(q if F(q*q,S*S)==x else q+1,S)

# Exact one-variable wrong-excursion minimization and the Lagrange equal-gap constant.
ys=[F(a,b) for a in range(1,38) for b in range(1,21)]
for y in ys:
    u0=min(F(1),max(F(0),2-y))
    expr=lambda u:y+2*u+(1+abs(1-u))**2/y
    ck('wrong_piece_exact_at_minimizer',expr(u0)==fm(y))
    for u in [F(0),F(1),F(2),u0,F(1,2),F(3,2),F(1,3),F(11,7),F(9,8)]:
        ck('wrong_piece_global_lower',expr(u)>=fm(y))
for n in range(2,101):
    c=F(n-1,n+1);L=lam(n)
    ck('matching_rate_identity',L==1-c*c)
    ck('pointwise_price_strict',1/L==F((n+1)**2,4*n)>1)
    yp=1/c;ym=2/c
    ck('correct_Lagrange_minimizer',fp(yp)-L*yp==2*c-2)
    ck('wrong_Lagrange_minimizer',fm(ym)-L*ym==4*c)
    ck('matching_variational_equality',fm(ym)+(n-1)*fp(yp)==L*(ym+(n-1)*yp))
    for y in [F(1,3),F(2,5),F(1),F(3,2),F(2),F(4),F(13),yp,ym]+[rng.choice(ys) for _ in range(13)]:
        ck('correct_Lagrange_global',fp(y)-L*y>=2*c-2)
        ck('wrong_Lagrange_global',fm(y)-L*y>=4*c)
    for rep in range(12):
        y=[rng.choice(ys) for _ in range(n)];mu=[F(rng.randrange(1,11),rng.randrange(1,11)) for _ in range(n)]
        j=rng.randrange(n);fs=[fm(y[i]) if i==j else fp(y[i]) for i in range(n)]
        ck('variational_all_profiles',sum(mu[i]*fs[i] for i in range(n))>=L*min(mu)**2*sum(y[i]/mu[i] for i in range(n)))

# Static-oracle certificate (n<=17) with literal outward radical bounds and
# exact rational y vectors. Only a contrast; main theorem all n.
for n in range(2,18):
    for rep in range(150):
        z=[rng.randrange(1,100) for _ in range(n)];p=[F(a,sum(z)) for a in z]
        j=rng.randrange(n);pj=p[j];P=sqrt_range(pj);Q=sqrt_range(1-pj)
        # conservative interval lower for positive wrong term, upper for rest
        pos=4*Q[0]/P[1]; neg=F(0)
        for i in range(n):
            if i==j:continue
            neg+=2*sqrt_range(p[i])[1]/(1+sqrt_range(1-p[i])[0])
        ck('static_radical_certificate',pos>=neg)
        # exact condition in the Cauchy comparison at n<=17
        ck('static_dimension_guard',4*(1+P[0])**2 >= (n-1)*pj)
        # physical y bounds are in radicals only through p weights, use conservative intervals
        yy=[rng.choice(ys) for _ in range(n)];sumlo=F(0)
        for i in range(n):
            r=(fm(yy[i]) if i==j else fp(yy[i]))-p[i]*yy[i]
            lo,hi=sqrt_range(p[i]);sumlo += r/(hi if r>=0 else lo)
        ck('static_actual_y_tuple',sumlo>=0)

# Exact Gaussian sign-likelihood score ordering (no density approximation).
for n in range(2,10):
    signs=list(product((-1,1),repeat=n))
    for rep in range(75):
        S=[F(rng.randrange(-30,31),rng.randrange(1,10)) for _ in range(n)]
        scores=[sum(s*x for s,x in zip(e,S)) for e in signs]
        descending=sorted(scores,reverse=True)
        ck('Bayes_max_score',descending[0]==sum(abs(a) for a in S))
        ck('Bayes_second_score',descending[1]==V(S))
        for k in (0,len(scores)-1,scores.index(descending[0]),rng.randrange(len(scores))):
            ck('Bayes_any_excluded_label',max(s for i,s in enumerate(scores) if i!=k)>=V(S))

# Exhaustive two-phase drift lower over counts and all late selected-arm totals.
def compositions(t,n):
    if n==1:yield (t,);return
    for a in range(t+1):
        for x in compositions(t-a,n-1):yield (a,)+x
for n in range(2,6):
    for T in range(1,20):
        tau=n*T//(n+1);L=T-tau;c=F(n-1,n+1);h=F(7,11)
        for P in compositions(tau,n):
            j=min(range(n),key=lambda i:(P[i],i));m=P[j]
            ck('aux_prefix_min_count',m<=F(tau,n) and L>=m)
            for q in range(L+1):
                # Place the non-j late draws arbitrarily; V lower is independent of their split.
                late=[0]*n;late[j]=q;late[(j+1)%n]=L-q
                D=[h*(P[i]+late[i]) for i in range(n)];D[j]=h*max(0,m-q)
                ck('aux_drifts_nonnegative',min(D)>=0)
                if q<=m:
                    ck('aux_before_cancel_identity',sum(D)-2*D[j]==h*(T-2*m))
                else:
                    ck('aux_after_cancel_identity',D[j]==0 and sum(D)>=h*(tau-m))
                ck('aux_count_only_drift_bound',V(D)>=h*T*c-h)
                # The exact scalar shift-square ledger (conditional KL twice).
                active=tau+(L-q)+min(m,q)
                ck('aux_KL_path_budget',0<=active<=T)

# Literal adaptive phase interfaces, count-only drift rule, and exact martingale
# residue *algebra* on arbitrary synthetic histories (not probabilistic claims).
for rep in range(1500):
    n=rng.randrange(2,15);T=rng.randrange(n,150);tau=n*T//(n+1);L=T-tau
    h=F(rng.randrange(1,10),rng.randrange(1,10));N=[0]*n;S=[F(0)]*n;D=[F(0)]*n;B=[F(0)]*n;shift2=F(0)
    j=None;m=None;q=0
    for t in range(T):
        if t==tau:
            j=min(range(n),key=lambda i:(N[i],i));m=N[j]
        policy=rep%5
        if policy==0:i=min(range(n),key=lambda i:(B[i],i))
        elif policy==1:i=max(range(n),key=lambda i:(abs(S[i]),-i))
        elif policy==2:i=rng.randrange(n)
        elif policy==3:i=0
        else:i=min(range(n),key=lambda i:(abs(S[i]),i))
        if t<tau or i!=j:d=h
        elif q<m:d=-h;q+=1
        else:d=F(0);q+=1
        shock=F(rng.randrange(-35,36),17);S[i]+=d+shock;D[i]+=d;N[i]+=1;B[i]=max(B[i],abs(S[i]));shift2+=d*d
    ck('aux_literal_history_budget',sum(N)==T and shift2<=T*h*h)
    ck('aux_literal_history_V',V(D)>=h*T*F(n-1,n+1)-h)
    ck('aux_exact_V_Lipschitz',abs(V(S)-V(D))<=3*sum(abs(a-b) for a,b in zip(S,D)))

# Actual historical-record sample-prefix algorithm, on arbitrary exact rational
# sequences. Verify invariants and finite deterministic prefix energy bounds.
for rep in range(2500):
    n=rng.randrange(2,12);T=rng.randrange(n,150)
    mu=[F(rng.randrange(1,8),rng.randrange(1,8))*rng.choice((-1,1)) for _ in range(n)]
    streams=[[mu[i]+F(rng.randrange(-50,51),13) for _ in range(T)] for i in range(n)]
    S=[F(0)]*n;B=[F(0)]*n;N=[0]*n;pref=[[F(0)] for _ in range(n)];previous=[F(0)]*n;M=F(0);minrec=F(0)
    for t in range(T):
        i=t if t<n else min(range(n),key=lambda j:(B[j],j))
        previous[i]=B[i]
        v=streams[i][N[i]];N[i]+=1;S[i]+=v;pref[i].append(S[i]);B[i]=max(B[i],abs(S[i]));M=max(M,abs(v))
        ck('record_min_monotonic',min(B)>=minrec);minrec=min(B)
        ck('record_exact_stream_prefix',S[i]==sum(streams[i][:N[i]]))
    beta=min(B);H=sum(1/(u*u) for u in mu)
    for i in range(n):
        ck('record_overshoot_terminal',previous[i]<=beta and abs(S[i])<=beta+M)
        ck('record_prefix_max',B[i]==max(abs(a) for a in pref[i]))
    for j in range(n):
        if mu[j]*S[j]>0:continue
        # Reflect drift/observations so true sign positive and terminal wrong nonpositive.
        for i in range(n):
            if beta==0:rr=1
            else:rr=next(r for r in range(1,N[i]+1) if abs(pref[i][r])>=beta)
            a=abs(mu[i]);sign=sgn(mu[i]);hit=sign*pref[i][rr];term=sign*S[i];t=F(N[i]);r=F(rr);s=t-r
            raw=(hit-a*r)**2/r
            if s:raw+=(term-hit-a*s)**2/s
            ck('record_actual_two_prefix_energy_terminal',raw>=(term-a*t)**2/t)
            if beta>0:
                if i==j and term<=0:
                    w=-term;Vmin=beta+abs(beta-w)
                    ck('record_wrong_literal_variation',abs(hit)+abs(term-hit)>=Vmin)
                    ck('record_wrong_literal_energy',raw>=a*a*t+2*a*w+Vmin*Vmin/t)
                    y=a*t/beta
                    ck('record_wrong_literal_piece',raw>=beta*a*fm(y))
                elif a*t<=beta:
                    ck('record_correct_early_hit_energy',raw>=(beta-a*t)**2/t)
                elif a*t>=beta+M:
                    ck('record_correct_overshoot_adjusted',raw>=(a*t-beta-M)**2/t)
    ck('record_terminal_budget',sum(N)==T)

# Target-pattern verification path invariants for arbitrary synthetic observations.
for rep in range(1500):
    n=rng.randrange(2,13);T=rng.randrange(2*n,200);ep=F(rng.randrange(1,9),10)
    q=int(ep*T/n);left=T-n*q;target=[rng.choice((-1,1)) for _ in range(n)];true=[rng.choice((-1,1)) for _ in range(n)]
    pilot=[rng.choice((-1,1)) for _ in range(n)]
    if pilot==target:out=target;cho=None
    else:
        cho=next(i for i in range(n) if pilot[i]!=target[i]);fresh=rng.choice((-1,1));out=pilot if fresh==pilot[cho] else target
        ck('target_confirmation_literal_mismatch',pilot[cho]!=target[cho])
        if true==pilot and fresh==true[cho]:ck('target_all_correct_confirmation',out==true)
        if true==target and out!=true:ck('target_error_requires_fresh_wrong',fresh!=true[cho])
    ck('target_budget',n*q+left==T and left>=F(1-ep)*T and len(out)==n)

print(json.dumps({'exact_structural_controls':sum(C.values()),'counts':dict(sorted(C.items())),
 'exact_rates':[{'n':n,'J_relative_rate':str(lam(n)),'exact_adaptive_pointwise_price':str(1/lam(n)),'equal_unit_gap_error_exponent':str(lam(n)/2),'static_unit_gap_exponent':str(F(1,2*n)),'static_minimax_one_certified':n<=17} for n in [2,3,4,8,16,17,18,32,100]],
 'note':'Rational deterministic checks of path identities and inequalities, not Monte Carlo probabilities or hardware measurements.'},sort_keys=True,indent=2))
