#!/usr/bin/env python3
"""Deterministic exact rational and interval controls; not probability simulations."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from random import Random
import json

C=Counter(); rng=Random(202612291722)
def check(tag,x):
    if not x: raise AssertionError(tag)
    C[tag]+=1

def ceilq(x): return -((-x.numerator)//x.denominator)
@lru_cache(maxsize=None)
def log_unit(x):
    assert 1<=x<=2
    z=(x-1)/(x+1); acc=F(0); p=z; zz=z*z; K=14
    for k in range(K):
        acc+=2*p/(2*k+1);p*=zz
    tail=2*p/((2*K+1)*(1-zz))
    return acc,acc+tail
@lru_cache(maxsize=None)
def logint(q):
    q=F(q);assert q>0
    if q<1:
        a,b=logint(1/q);return -b,-a
    m=0
    while q>2:q/=2;m+=1
    # First outward-round the argument to a fixed dyadic denominator.
    # Monotonicity then gives a certified enclosure with bounded rational sizes.
    grid=2**24; numer=(q.numerator*grid)//q.denominator
    low=F(numer,grid); high=F(numer+(low!=q),grid)
    a,_=log_unit(low);_,b=log_unit(high);c,d=log_unit(F(2))
    return a+m*c,b+m*d

def root_hi(x):
    x=F(x);S=10**8;q=isqrt(x.numerator*S*S//x.denominator)
    return F(q if F(q*q,S*S)==x else q+1,S)

def top(mu,A,k): return frozenset(sorted(A,key=lambda i:(-mu[i],i))[:k])
def gamma(mu,v,u,k):
    I=top(mu,range(len(mu)),k)
    return min((mu[i]-mu[j])**2/(2*(v[i]/u[i]+v[j]/u[j])) for i in I for j in range(len(mu)) if j not in I)
def KLint(a,s,b,t):
    lo,hi=logint(F(t,s)); z=(a-b)**2/t+s/t-1
    return (z+lo)/2,(z+hi)/2

def spread_sched(n,t):return [None,None]+[min(F(1),F(t,s)) for s in range(2,n+1)]
def free_sched(n):
    H=[F(0)]
    for i in range(1,n+1):H.append(H[-1]+F(1,i))
    b=[None,None]+[1/(s*(1+H[n]-H[s])) for s in range(2,n+1)]
    return b,H

def Z(b): return 2*b[2]+sum(b[3:])
def target(b,T,n,s):return ceilq((T-n)*b[s]/Z(b))

# Finite literal equal-count ledgers, monotonicity and exactly enclosed logs.
for n in list(range(2,106))+[127,193,256,389,512]:
    b,H=free_sched(n);z=Z(b)
    prod=F(1)
    for s in range(2,n+1):
        if s<n:
            check('free_exact_denominator_increment',1/b[s+1]-1/b[s]==H[n]-H[s])
            check('free_monotonic',b[s]>=b[s+1])
        prod*=1+b[s]
        if s<=50 or s in (n,n//2,n//3):
            lo,hi=logint(1+b[s])
            check('log_telescope_summand',b[s]/(1+b[s])<=hi and lo<=b[s])
    check('free_telescope_exact_product',prod==H[n])
    # Sum of exact interval bounds is the same log of the exact rational product;
    # use a separate cheap harmonic upper/lower for the magnitude of Z.
    lo,hi=logint(H[n]);check('free_telescope_Z_upper',z<=3*lo)
    check('free_telescope_Z_positive',z>0)
    for t in (F(1),F(6,5),F(2),F(7),F(11,2),F(n,3),F(n),F(3*n),F(n*n)):
        if t<1:continue
        a=spread_sched(n,t); zz=Z(a)
        lo,hi=logint(1+F(n,t));F_lo=t*lo;F_hi=t*hi
        check('known_bound_schedule_mass',zz<=4*F_lo)
        check('known_bound_schedule_monotonic',all(a[i]>=a[i+1] for i in range(2,n)))
        S=range(2,n+1) if n<20 else sorted(set([2,3,n,n//2,max(2,n//3),min(n,max(2,int(t))),min(n,max(2,int(t)+1))]))
        for s in S:
            if s>n:continue
            check('known_bound_pointwise',a[s]*max(1,F(s,t))==1)
            check('free_envelope_all_spreads',3*b[s]*max(1,F(s,t))*F_lo>=1)
            # exact lower of theorem A: sqrt(t) and sqrt(a) bounded above.
        for sched in (a,b):
            T=n+37
            den=Z(sched)
            q=[None,None]+[ceilq((T-n)*sched[s]/den) for s in range(2,n+1)]
            check('equal_count_full_budget',2*q[2]+sum(q[3:])<=T)
            for s in S:
                if s<=n:check('equal_count_early_bank_budget',s*q[s]+sum(q[s+1:])<=T)
        if n<50:
            m=n//2+1 if n%2==0 else (n+1)//2+1
            rh=root_hi(t)
            LB=sum(t/(rh+root_hi(i))**2 for i in range(1,m))
            check('known_bound_finite_profile_lower',8*LB>=F_hi)

# Actual independent per-arm prefix interfaces with deterministic rational samples.
def select(x,A,p):
    q=sorted(A,key=lambda i:(-x[i],i))
    candidates=[(x[i]-x[q[p]],i,True) for i in q[:p]]+[(x[q[p-1]]-x[i],i,False) for i in q[p:]]
    _,j,a=max(candidates,key=lambda t:(t[0],-t[1]));return j,a
for rep in range(1250):
    n=rng.randrange(2,10);k=rng.randrange(1,n);T=n+rng.randrange(4,110)
    s=[F(rng.randrange(1,10),rng.randrange(1,5)) for _ in range(n)];v=[x*x for x in s]
    r2=max(v)/min(v)
    b=spread_sched(n,r2) if rep%2 else free_sched(n)[0]
    mu=[F(x,13) for x in rng.sample(range(-24,25),n)]
    I=top(mu,range(n),k);p=k;A=set(range(n));out=set();clean=True
    N=[0]*n;sums=[F(0)]*n
    streams=[[mu[i]+F(rng.randrange(-40,41),19)*s[i] for _ in range(T)] for i in range(n)]
    z=[rng.randrange(1,20) for _ in range(n)];u=[F(a,sum(z)) for a in z];Gm=gamma(mu,v,u,k)
    while 0<p<len(A):
        q=target(b,T,n,len(A));x={}
        for i in sorted(A):
            check('stream_count_monotonic',q>=N[i]);sums[i]+=sum(streams[i][N[i]:q]);N[i]=q;x[i]=sums[i]/q
            check('stream_literal_prefix',x[i]==sum(streams[i][:q])/q)
        check('stream_literal_budget',sum(N)<=T)
        j,a=select(x,A,p)
        if clean:
            check('stream_true_class_count',len(A.intersection(I))==p)
            M=sorted((mu[i] for i in A),reverse=True);G=max(M[0]-M[p],M[p-1]-M[-1])
            V=sum(v[i] for i in A);vmax=max(v[i] for i in A)
            check('stream_oracle_gap_mass',G*G>=2*Gm*V)
            check('stream_spread_mass',V>=vmax*max(1,F(len(A),r2)))
            if a!=(j in I):
                check('stream_first_mistake',4*max(abs(x[i]-mu[i]) for i in A)>=G)
                clean=False
        if a:out.add(j);p-=1
        A.remove(j)
    if p==len(A):out.update(A)
    check('stream_terminal_budget_and_cardinality',sum(N)<=T and len(out)==k)
    if clean:check('stream_clean_correct',out==I)

# Hierarchical changed-variance bank: actual finite Gaussian KL intervals and
# explicit rational lower certificates to all Gaussian static cross-pair rates.
rec=[]
for n in range(2,11):
    for k in range(1,n):
        m=max(k,n-k)+1;reflect=k>n-k;k0=n-k if reflect else k
        M=10**6*n
        x=[F(0)]+[F(-M**(2*(i+1))) for i in range(1,m)]+[F(M**(2*m+3))]*(n-m)
        for mode in ('adapt',1,2,7,100):
            total=F(0)
            for j in range(1,m):
                t=F(j if mode=='adapt' else mode); r=root_hi(t);h=root_hi(j)
                z=x.copy();d=F(M**(2*(j+1)+1));z[j]=d
                v=[F(1)]*n;v[j]=t
                ep=F(1,10**5) if n-j-1 else F(0)
                wj=(1-ep)*r/(r+h)
                w=[(1-ep-wj)/j]*j+[wj]
                if n-j-1:w += [ep/(n-j-1)]*(n-j-1)
                check('bank_allocation_exact',sum(w)==1 and min(w)>0)
                lo,hi=KLint(x[j],F(1),z[j],t)
                check('bank_KL_interval',0<lo<=hi)
                # With rational supersets of sqrt(t) and sqrt(j), actual denominator is no larger.
                bound=(1-ep)*d*d/(2*(r+h)**2)
                raw=gamma(z,v,w,k0)
                check('bank_actual_crosspair_certificate',raw>=bound)
                check('bank_changed_answer',top(z,range(n),k0)!=top(x,range(n),k0))
                if reflect:check('bank_reflection_oracle',gamma([-a for a in z],v,w,k)==raw)
                scale=F(1,1+2*M**(2*m+3));shift=-min(x)*scale
                zx=[a*scale+shift for a in z];xx=[a*scale+shift for a in x];vv=[a*scale*scale for a in v]
                check('bank_common_affine_means_variances',all(0<=a<=1 for a in zx+xx) and all(0<a<=1 for a in vv))
                check('bank_common_affine_oracle_invariance',gamma(zx,vv,w,k0)==raw)
                check('bank_common_affine_KL_invariance',KLint(xx[j],scale*scale,zx[j],vv[j])==(lo,hi))
                P=raw/hi
                check('bank_finite_ratio_lower',P>=t/(3*(t+j)))
                if mode=='adapt':
                    check('bank_adaptation_ratio_quarter',P>=F(24,100))
                    total+=P/(t*logint(1+F(n,t))[1])
                else:total+=P
            if mode!='adapt':check('bank_finite_full_R_lower',12*total>=mode*logint(1+F(n,mode))[1])
            if n in (4,8,10) and k in (1,n//2,n-1):
                rec.append({'n':n,'k':k,'variance_growth_mode':mode,'rational_certificate_milli':1000*total.numerator//total.denominator})

# Separate n-way near-tie cluster, changing each arm individually and its variance.
for n in range(2,13):
    for k in range(1,n):
        for eta in (F(1,10),F(1,100),F(1,1000)):
            eps=eta*eta/F(10**5*n**3)
            x=[(1-eta)/2+eta*F(i+1,n+1) for i in range(n)];Tset=top(x,range(n),k);s0=eps**4
            total=F(0)
            for j in range(n):
                y=x.copy(); y[j]=F(0 if j in Tset else 1); v=[s0]*n;v[j]=eps**2
                w=[eps/(n-1)]*n;w[j]=1-eps
                check('cluster_allocation_exact',sum(w)==1 and all(0<a<=1 for a in v) and all(0<=a<=1 for a in x+y))
                check('cluster_single_change_switch',top(y,range(n),k)!=Tset and sum(a!=b for a,b in zip(x,y))==1)
                raw=gamma(y,v,w,k);lo,hi=KLint(x[j],s0,y[j],v[j])
                LB=raw/hi
                target_ratio=((1-eta)/(1+eta))**2
                check('cluster_each_ratio_near_one',LB>=F(999,1000)*target_ratio)
                # Explicit j-cross minimum and all-unchanged cross pairs certify the asymptotics.
                den=2*(eps**2/(1-eps)+(n-1)*eps**3)
                bound=((1-eta)/2)**2/den
                I=top(y,range(n),k)
                for a in I:
                    for b in range(n):
                        if b not in I:
                            check('cluster_all_crosspair_certificate',(y[a]-y[b])**2/(2*(v[a]/w[a]+v[b]/w[b]))>=bound)
                total+=LB
            check('cluster_full_n_forces',total>=n*F(999,1000)*((1-eta)/(1+eta))**2)
            if eta==F(1,1000):check('cluster_full_n_near_endpoint',total>=n*F(99,100))
            if n in (4,8,12) and k in (1,n//2,n-1) and eta==F(1,1000):
                rec.append({'n':n,'k':k,'cluster_width':str(eta),'rational_certificate_milli':1000*total.numerator//total.denominator})

# Two-arm translated family: rational minimizers and explicit KL upper remainder.
for R in [F(1),F(11,10),F(3,2),F(2),F(4),F(10),F(100)]:
    expected=2*(R*R+1)/(R+1)**2
    for z in range(101):
        u=F(z,100); weights=[u,1-u]; minn=[]
        for v in ([R*R,F(1)],[F(1),R*R]):
            A=u/v[0];B=(1-u)/v[1];alpha=B/(A+B)
            q=(R+1)**2*(A*alpha*alpha+B*(1-alpha)**2)
            check('two_arm_exact_translation_min',q==(R+1)**2*A*B/(A+B))
            minn.append(q)
            D=F(10**7);y=[-alpha*D,(1-alpha)*D];x=[F(1),F(0)]
            raw=D*D/(2*(R+1)**2)
            hi=sum(weights[i]*KLint(x[i],F(1),y[i],v[i])[1] for i in range(2))/raw
            rem=(R+1)**2*(2/D+(1+logint(R*R)[1])/(D*D))
            check('two_arm_finite_KL_remainder',hi<=q+rem)
        check('two_arm_global_exact_ratio_lower',min(minn)<=1/expected)
        if z==50:check('two_arm_uniform_attains',min(minn)==1/expected)

print(json.dumps({'exact_structural_controls':sum(C.values()),'counts':dict(sorted(C.items())),
 'finite_certificates':rec,'note':'Exact rational and logarithm-interval arithmetic only; no random Gaussian trials or hardware measurements.'},sort_keys=True,indent=2))
