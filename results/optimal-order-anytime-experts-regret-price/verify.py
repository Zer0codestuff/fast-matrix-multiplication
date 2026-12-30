#!/usr/bin/env python3
"""Finite exact interval, combinatorial and rational controls (no floats)."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import comb,isqrt
from collections import Counter,defaultdict
import json,random

S=1<<112
EPS=Q(1,1<<35)
checks=Counter();records={}
def ck(k,v=True):
    assert v,k
    checks[k]+=1
def ceildiv(x,y):return -((-x)//y)
class R:
    __slots__=('l','h')
    def __init__(self,l,h=None):
        self.l=l;self.h=l if h is None else h
        assert self.l<=self.h
    def __add__(a,b):
        if not isinstance(b,R):b=rat(b)
        return R(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return R(-a.h,-a.l)
    def __sub__(a,b):return a+-b if isinstance(b,R) else a+-rat(b)
    def __rsub__(a,b):return rat(b)+-a
    def __mul__(a,b):
        if not isinstance(b,R):b=rat(b)
        xs=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]
        return R(min(xs)//S,ceildiv(max(xs),S))
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,R):b=rat(b)
        assert b.l>0
        pairs=[(a.l*S,b.l),(a.l*S,b.h),(a.h*S,b.l),(a.h*S,b.h)]
        return R(min(u//v for u,v in pairs),max(ceildiv(u,v) for u,v in pairs))
    def __rtruediv__(a,b):return rat(b)/a
    def sqrt(a):
        assert a.l>=0
        lo=isqrt(a.l*S);hi=isqrt(a.h*S)
        return R(lo,hi+(hi*hi<a.h*S))
    def pos(a):return R(max(0,a.l),max(0,a.h))
    def minimum(a,b):return R(min(a.l,b.l),min(a.h,b.h))
    def lower(a):return Q(a.l,S)
    def upper(a):return Q(a.h,S)
    def mid(a):return Q(a.l+a.h,2*S)
    def absmax(a):return Q(max(abs(a.l),abs(a.h)),S)
    def width(a):return Q(a.h-a.l,S)
def rat(x):
    if isinstance(x,R):return x
    if isinstance(x,int):return R(x*S)
    x=Q(x)
    return R((x.numerator*S)//x.denominator,ceildiv(x.numerator*S,x.denominator))
@lru_cache(maxsize=30000)
def ser(l,h):
    z=R(l,h);assert z.l>=0
    xx=z*z/2
    t=rat(1);E=t;J=t;H=rat(-1)
    for k in range(1,700):
        t=t*xx/k
        E+=t;J+=t/(2*k+1);H+=t/(2*k-1)
        if t.h<=6 and xx.h<(k+1)*S//2:
            # Remaining positive tail bounded by t*q/(1-q), here q<=1/2.
            E=R(E.l,E.h+t.h)
            J=R(J.l,J.h+t.h)
            H=R(H.l,H.h+t.h)
            return E,z*J,H
    raise AssertionError('series not converged')
def serz(z):return ser(z.l,z.h)
def droot(n):
    lo=Q(0);hi=Q(4)
    while serz(rat(hi))[2].upper()<n-1:hi*=2
    for _ in range(66):
        mid=(lo+hi)/2
        h=serz(rat(mid))[2]
        if h.upper()<n-1:lo=mid
        elif h.lower()>n-1:hi=mid
        else:break
    ck("root_left",serz(rat(lo))[2].upper()<=n-1)
    ck("root_right",serz(rat(hi))[2].lower()>=n-1)
    ck("root_width",hi-lo<Q(1,1<<58))
    return R((lo*S).__floor__(),(hi*S).__ceil__())
roots={}
for n in [2,3,4,5,8,16,64,256,1024,1<<15,1<<20]:
    d=droot(n)
    roots[n]=d
    E,I,H=serz(d)
    bound=(E+n-1)/(2*I)
    ck("root_bound_identity_interval",bound.lower()<=d.upper()/2 and bound.upper()>=d.lower()/2)
    records["d_over_two_bracket_n"+str(n)]=[str(d.lower()/2),str(d.upper()/2)]

class Env:
    def __init__(self,d):
        self.d=d;self.E,self.I,self.H=serz(d)
    @lru_cache(maxsize=40000)
    def U(self,t,x):
        x=rat(x)
        if t==0:return x.pos()
        scale=rat(t).sqrt()/2
        z=(x/scale).pos().minimum(self.d)
        h=serz(z)[2]
        return scale*h/self.I+(x-scale*self.d).pos()
    @lru_cache(maxsize=40000)
    def deriv(self,t,x):
        assert t>0
        scale=rat(t).sqrt()/2
        z=(rat(x)/scale).pos().minimum(self.d)
        return serz(z)[1]/self.I
    def coeff(self,n):return (self.E+n-1)/(2*self.I)

# Exact rational intervals for clipped scalar supermartingale, with explicit tolerance.
for dd in [Q(1),Q(3,2),Q(2),Q(5,2)]:
    env=Env(rat(dd))
    for t in range(0,8):
        for x in [Q(i,4) for i in range(-10,21)]:
            now=env.U(t,x)
            if t:
                scale=rat(t).sqrt()/2
                ck("scalar_left_support", now.upper()>=(-scale/env.I).lower())
                ck("scalar_right_support",now.upper()>=(rat(x)-scale*env.E/env.I).lower())
            for a in [Q(i,8) for i in range(9)]:
                nxt=(1-a)*env.U(t+1,x-a)+a*env.U(t+1,x+1-a)
                ck("scalar_bernoulli_interval",nxt.upper()<=now.lower()+Q(1,1<<80))
            # Nondecrease, 1-Lipschitz, convex midpoint.
            u0=env.U(t,x-Q(1,4));u1=env.U(t,x);u2=env.U(t,x+Q(1,4))
            ck("scalar_monotone_interval",u0.upper()<=u1.lower()+Q(1,1<<80))
            ck("scalar_lipschitz_interval",u1.upper()-u0.lower()<=Q(1,4)+Q(1,1<<80))
            ck("scalar_convex_interval",2*u1.upper()<=u0.lower()+u2.lower()+Q(1,1<<80))
    env.U.cache_clear();env.deriv.cache_clear();ser.cache_clear()

def minshift(env,t,xs):
    n=len(xs)
    if t==0:return max(xs),rat(max(xs))
    lo=min(xs)-env.d.upper()*rat(t).sqrt().upper()/2-1
    hi=max(xs)+1
    def obj(b):return rat(b)+sum((env.U(t,x-b) for x in xs),rat(0))
    def slopes(b):return sum((env.deriv(t,x-b) for x in xs),rat(0))
    for _ in range(48):
        b=(lo+hi)/2
        z=slopes(b)
        if z.lower()>1:lo=b
        elif z.upper()<1:hi=b
        else:
            q=obj(b)
            # Convex objective subgradient 1-z gives a certified lower
            # bound anywhere in the bracket, including a flat minimizer.
            defect=(z-1).absmax()*(hi-lo)
            ck("minshift_subgradient_interval",defect<=Q(1,1<<38))
            return b,R((q.lower()-defect)*S//1,q.h)
    b=(lo+hi)/2
    objb=obj(b)
    defect=n*(hi-lo)
    ck("minshift_bracket",defect<=Q(1,1<<38))
    return b, R(((objb.lower()-defect)*S).__floor__(),objb.h)

def decide(env,t,xs,b):
    ss=[x-b for x in xs]
    def diffs(a):return [env.U(t+1,s+1-a)-env.U(t+1,s-a) for s in ss]
    def sm(ds):return sum(ds,rat(0))
    ds0=diffs(Q(0));ds1=diffs(Q(1))
    if sm(ds0).mid()<=1:a=Q(0);ds=ds0;branch=0
    elif sm(ds1).mid()>=1:a=Q(1);ds=ds1;branch=1
    else:
        lo=Q(0);hi=Q(1)
        for _ in range(48):
            a=(lo+hi)/2;ds=diffs(a);z=sm(ds)
            if z.lower()>1:lo=a
            elif z.upper()<1:hi=a
            else:break
        else:
            a=(lo+hi)/2;ds=diffs(a)
        branch=2
    pv=[max(Q(0),min(Q(1),z.mid())) for z in ds]
    tot=sum(pv)
    if tot>1:pv=[v/tot for v in pv]
    else:pv[0]+=1-tot
    ck("decision_simplex",sum(pv)==1 and min(pv)>=0 and max(pv)<=1)
    checks["decision_branch_"+str(branch)]+=1
    return a,pv,ss

# Actual algorithm prefixes, one-step candidate bound for all binary and
# several rational gain vectors. Exact intervals include an explicit
# finite tolerance for b/a approximations, not a proof of real rounding.
rng=random.Random(85542)
for n in [2,3,4,5,8]:
    env=Env(roots[n])
    for seed in range(2):
        xs=[Q(0)]*n;learner=Q(0)
        for t in range(0,8):
            b,P=minshift(env,t,xs)
            a,p,ss=decide(env,t,xs,b)
            rows=[tuple(map(Q,g)) for g in product((0,1),repeat=n)] if n<=4 else []
            rows += [tuple(Q(rng.randrange(9),8) for _ in range(n)) for _ in range(8)]
            for g in rows:
                lhs=rat(b+a)+sum((env.U(t+1,s+gain-a) for s,gain in zip(ss,g)),rat(0))
                rhs=P.lower()+sum(pi*gain for pi,gain in zip(p,g))
                ck("literal_algorithm_one_step_interval",lhs.upper()<=rhs+EPS)
                for s,gain in zip(ss,g):
                    dx=env.U(t+1,s+1-a)-env.U(t+1,s-a)
                    rhs2=env.U(t,s)+(gain-a)*dx
                    ck("literal_algorithm_scalar_chord_interval",env.U(t+1,s+gain-a).upper()<=rhs2.lower()+Q(1,1<<80))
            g=rows[rng.randrange(len(rows))]
            learner+=sum(pi*gi for pi,gi in zip(p,g))
            xs=[x+gi for x,gi in zip(xs,g)]
            regret=max(xs)-learner
            trueupper=(env.coeff(n)*rat(t+1).sqrt()).upper()
            ck("literal_algorithm_prefix_regret_interval",regret<=trueupper+(t+1)*EPS)
    env.U.cache_clear();env.deriv.cache_clear();ser.cache_clear()

# Exact balanced law vertices, finite fixed-horizon DP and monotone balancing.
def solve_rect(A,b,m):
    r=[list(map(Q,row))+[Q(bb)] for row,bb in zip(A,b)]
    ind=0
    for j in range(m):
        pivot=next((i for i in range(ind,len(r)) if r[i][j]),None)
        if pivot is None:return None
        r[ind],r[pivot]=r[pivot],r[ind]
        s=r[ind][j];r[ind]=[v/s for v in r[ind]]
        for k in range(len(r)):
            if k!=ind and r[k][j]:
                s=r[k][j];r[k]=[v-s*w for v,w in zip(r[k],r[ind])]
        ind+=1
    if any(not any(row[:m]) and row[-1] for row in r):return None
    return tuple(r[j][-1] for j in range(m))
@lru_cache(None)
def laws(n):
    verts=list(product((0,1),repeat=n));out=set()
    for m in range(1,n+1):
        for sup in combinations(verts,m):
            A=[[1]*m]+[[g[i]-g[0] for g in sup] for i in range(1,n)]
            probs=solve_rect(A,[1]+[0]*(n-1),m)
            if probs is None or min(probs)<=0:continue
            law=tuple(zip(sup,probs))
            out.add(law)
    res=sorted(out)
    for law in res:
        ck("literal_balanced_vertex",sum(p for g,p in law)==1)
        means=[sum(p*g[i] for g,p in law) for i in range(n)]
        ck("literal_balanced_vertex",len(set(means))==1)
    return tuple(res)
def key(x):return tuple(sorted(z-min(x) for z in x))
def add(x,g):return tuple(a+b for a,b in zip(x,g))
@lru_cache(None)
def v(n,r,x):
    if not r:return Q(max(x))
    return max(sum(p*(value(n,r-1,add(x,g))-g[0]) for g,p in law) for law in laws(n))
def value(n,r,x):return min(x)+v(n,r,key(x))
for n in (2,3,4):
    ls=laws(n);records["balanced_vertices_n"+str(n)]=len(ls)
    records["finite_fixed_values_n"+str(n)]=[str(value(n,T,(0,)*n)) for T in range(1,6)]
    for T in range(1,6):
        opt=Q(value(n,T,(0,)*n))
        ck("finite_DP_nonnegative",opt>=0)
        if n==2:
            ex=sum(Q(comb(T,j)*abs(2*j-T),2**(T+1)) for j in range(T+1))
            ck("finite_two_expert_exact",opt==ex)
        # Reconstruct a literal optimal adaptive law tape in original score labels.
        states={(0,)*n:Q(1)}
        expected_learner=Q(0)
        for j in range(T):
            nxt=defaultdict(Q)
            for x,w in states.items():
                law=max(ls,key=lambda law:sum(p*(value(n,T-j-1,add(x,g))-g[0]) for g,p in law))
                expected_learner+=w*sum(p*g[0] for g,p in law)
                for g,p in law:nxt[add(x,g)]+=w*p
            ck("literal_DP_probability_mass",sum(nxt.values())==1)
            states=dict(nxt)
        ck("literal_adaptive_balanced_DP_value",sum(w*max(x) for x,w in states.items())-expected_learner==opt)

    rng=random.Random(952+n);verts=list(product((0,1),repeat=n))
    for trial in range(40):
        ww=[rng.randrange(1,9) for _ in verts];mass=[Q(z,sum(ww)) for z in ww]
        means=[sum(p*g[i] for g,p in zip(verts,mass)) for i in range(n)]
        a=max(means)
        rates=[(a-m)/(1-m) if m<1 else Q(0) for m in means]
        new=defaultdict(Q)
        x=tuple(rng.randrange(4) for _ in range(n))
        for g,p in zip(verts,mass):
            zero=[i for i,z in enumerate(g) if not z]
            for flags in product((0,1),repeat=len(zero)):
                h=list(g);prob=p
                for i,fl in zip(zero,flags):
                    if fl:h[i]=1;prob*=rates[i]
                    else:prob*=1-rates[i]
                h=tuple(h)
                ck("literal_balance_monotone_gain",all(hi>=gi for hi,gi in zip(h,g)))
                if prob:new[h]+=prob
        ck("literal_balance_mass",sum(new.values())==1)
        for i in range(n):ck("literal_balance_means",sum(w*g[i] for g,w in new.items())==a)
        ck("literal_balance_dual_value",sum(w*value(n,1,add(x,g)) for g,w in new.items())>=sum(w*value(n,1,add(x,g)) for g,w in zip(verts,mass)))
    v.cache_clear()

# Literal finite independent sign tapes, adaptive consumption and sum identity.
for n in [2,3,4]:
    L=[law for law in laws(n) if len(law)==2][:3]
    assert len(L)>=1
    for tapes in product(*[list(product((0,1),repeat=3)) for _ in L]):
        seq=[];pref=[]
        for law,idx in zip(L,tapes):
            mean=sum(p*g[0] for g,p in law)
            tape=[tuple(Q(z)-mean for z in law[q][0]) for q in idx]
            rows=[(Q(0),)*n]
            for rr in tape:rows.append(add(rows[-1],rr))
            seq.append(tape);pref.append(rows)
        used=[0]*len(L);sumx=(Q(0),)*n
        for t in range(3):
            j=(t+int(abs(sumx[0])*2))%len(L)
            sumx=add(sumx,seq[j][used[j]]);used[j]+=1
            cmpx=tuple(sum(pref[k][used[k]][i] for k in range(len(L))) for i in range(n))
            ck("literal_tape_interleaving",cmpx==sumx)
            ceiling=sum(max(abs(z) for rr in pp for z in rr) for pp in pref)
            ck("literal_tape_small_ball",max(map(abs,sumx))<=ceiling)

# Exact sign-grid crossing counts and second-moment / union-over-independent-arms.
def counts(t):return {2*j-t:comb(t,j) for j in range(t+1)}
def cross(t,x,u):return x>=0 and x*x>=u*u*t
for T in [16,32,64,96,128]:
    for u in [Q(3,2),Q(2),Q(5,2),Q(3)]:
        M=int(u*u);ts=sorted(set(T+j*T//M for j in range(M+1)))
        single=[]
        for t in ts:
            p=Q(sum(w for x,w in counts(t).items() if cross(t,x,u)),2**t)
            single.append(p)
        e=sum(single);e2=e
        for ti,tj in combinations(ts,2):
            ways=0
            c0=counts(ti);c1=counts(tj-ti)
            for x,w in c0.items():
                if not cross(ti,x,u):continue
                for y,vv in c1.items():
                    if cross(tj,x+y,u):ways+=w*vv
            joint=Q(ways,2**tj)
            ck("literal_pair_cross_bounds",0<=joint<=min(single[ts.index(ti)],single[ts.index(tj)]))
            e2+=2*joint
        live={0:1};old=0
        for t in ts:
            nxt=defaultdict(int)
            for x,w in live.items():
                for y,vv in counts(t-old).items():
                    if not cross(t,x+y,u):nxt[x+y]+=w*vv
            live=dict(nxt);old=t
        p=1-Q(sum(live.values()),2**old)
        ck("literal_grid_cross_second_moment",p*e2>=e*e)
        ck("literal_grid_cross_union_bounds",max(single)<=p<=min(1,e))
        for n in [16,64,256]:
            fail=(1-p)**n
            ck("literal_independent_cross_amplification",0<=fail<=1-p)
        if T==128:records["cross_T128_u"+str(u)]=str(p)

print(json.dumps({"exact_checks":dict(sorted(checks.items())),
                  "total":sum(checks.values()),
                  "records":records,
                  "scope":"rational interval and finite combinatorial controls; analytical proof for infinite claims"},
                 sort_keys=True,indent=2))
