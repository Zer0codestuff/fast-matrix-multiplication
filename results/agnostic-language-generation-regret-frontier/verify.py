#!/usr/bin/env python3
"""Exact finite controls for the proof, not a proof of its asymptotic statements."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import comb
import json
import random

checks=Counter()
records={}
def ck(key,expr):
    assert expr,key
    checks[key]+=1

def add(a,b,q): return a^b if q==4 else (a+b)%q
def mul(a,b,q):
    if q!=4:return a*b%q
    ans=0
    while b:
        if b&1: ans^=a
        b>>=1; a<<=1
        if a&4:a^=7
    return ans
def dot(a,b,q):
    d=0
    for x,y in zip(a,b):d=add(d,mul(x,y,q),q)
    return d

def projective(r,q):
    pts=[x for x in product(range(q),repeat=r+1) if any(x) and next(y for y in x if y)!=0 and next(y for y in x if y)==1]
    F=[[int(dot(x,y,q)==0) for y in pts] for x in pts]
    N=len(pts); k=sum(q**i for i in range(r)); lam=sum(q**i for i in range(r-1))
    ck("projective_size",N==sum(q**i for i in range(r+1)))
    for row in F:ck("projective_row",sum(row)==k)
    for i in range(N):
        for j in range(N):
            ck("projective_gram",sum(F[h][i]*F[h][j] for h in range(N))==lam+(q**(r-1) if i==j else 0))
    rng=random.Random(137+r*100+q)
    for _ in range(20):
        z=[rng.randrange(-3,4) for _ in pts]
        fz=[sum(x*y for x,y in zip(row,z)) for row in F]
        ck("projective_norm",sum(x*x for x in fz)==q**(r-1)*sum(x*x for x in z)+lam*sum(z)**2)
        ck("projective_max",N*max(abs(x) for x in fz)**2>=q**(r-1)*sum(x*x for x in z))
    return F

def ldim(rows, tails=True):
    nh=len(rows); n=len(rows[0]); full=(1<<nh)-1
    masks=[sum(row[i]<<j for j,row in enumerate(rows)) for i in range(n)]
    if tails:masks += [1<<j for j in range(nh)]
    masks=list(set(masks))
    @lru_cache(None)
    def shatters(S,d):
        if S.bit_count()<(1<<d):return False
        if d==0:return True
        for A in masks:
            a,b=S&A,S&~A
            if a.bit_count()>=(1<<(d-1)) and b.bit_count()>=(1<<(d-1)):
                if shatters(a,d-1) and shatters(b,d-1):return True
        return False
    return next(d for d in range(nh.bit_length()-1,-1,-1) if shatters(full,d))

banks={}
for r,q in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(4,2)]:
    F=projective(r,q); banks[r,q]=F
    if len(F)<=15:
        d=ldim(F); db=ldim([[1-x for x in row] for row in F])
        both=ldim(F+[[1-x for x in row] for row in F])
        ck("literal_ldim",d<=r and db<=r and both<=2*r+1)
        records[f"PG({r},{q})_ldim"]=[d,db,both]

# Exhaustive explicit adversary histories against several distinct deterministic
# generators. Each noncore emission is either a unique language's private tail
# representative or a point outside the entire family.
def check_deletion_game(F,k,t,policy):
    N=len(F); L=len(F)*2
    signed=F+[[1-x for x in row] for row in F]
    # Keep k small. These are all actual comparator languages, tail IDs included.
    labels=list(product(range(L),repeat=k))
    EU=Q(0); total=Q(0); maxU=0; leaves=0; minmax=None
    def output(hist,gen):
        legal=[(j,x) for j in range(k) for x in range(N) if (j,x) not in hist]
        p=len(hist)
        if policy==0: return legal[0]
        if policy==1: return (k,0)
        if policy==2: return (k+1,0) if p%2 else legal[-1]
        if policy==3:
            return legal[(sum(j*N+x for j,x in hist)*7+p*11+3)%len(legal)]
        if policy==4: return gen[-1] if gen and gen[-1] in legal else legal[N//2 % len(legal)]
        if policy==5:return (k,(sum(j*N+x for j,x in hist)+p)%len(labels)) if p%3==1 else legal[-1]
        raise AssertionError
    def dfs(hist,gen,prob,U):
        nonlocal EU,total,maxU,leaves,minmax
        if len(hist)==t:
            leaves+=1; total+=prob; EU+=prob*sum(U); maxU=max(maxU,sum(U))
            M=sum(j>=k for j,x in gen)
            Z=[]; Mj=[]
            for j in range(k):
                Z.append([gen.count((j,x))-hist.count((j,x)) for x in range(N)])
                Mj.append(sum(v==j for v,x in hist)-sum(v==j for v,x in gen))
                ck("local_emission_ledger",Mj[j]>=0 and sum(Z[j])==-Mj[j])
                ck("permanent_unmatched",sum(z*z for z in Z[j])>=U[j])
                ck("literal_deleted_core",sum(z==-1 for z in Z[j])==U[j])
            ck("total_emission_ledger",sum(Mj)==M)
            scores=[]; raw_best=0
            cores=[]
            for j in range(k):
                local=[-sum(a*b for a,b in zip(row,Z[j])) for row in signed]
                fz=[sum(a*b for a,b in zip(row,Z[j])) for row in F]
                ck("paired_core_actual",all(local[i]==-fz[i] and local[i+N]==Mj[j]+fz[i] for i in range(N)))
                mx=max(local);raw_best+=mx
                ck("local_spectral_lower",mx>=max(abs(a) for a in fz))
                cores.append(local)
            for idx,lab in enumerate(labels):
                # Compute every comparator score by literally evaluating all
                # generated and demonstrated points; independently check gauge.
                def h(p):
                    j,x=p
                    if j<k:return signed[lab[j]][x]
                    return int(j==k and x==idx)
                score=sum(h(x) for x in hist)-sum(h(a) for a in gen)
                expected=sum(cores[j][lab[j]] for j in range(k))-gen.count((k,idx))
                ck("physical_regret",score==expected)
                scores.append(score)
            worst=max(scores);minmax=worst if minmax is None else min(minmax,worst)
            ck("private_tail_debit",worst>=raw_best-M)
            ck("average_regret",4*sum(scores)>=len(labels)*M)
            ck("combine_debits",5*worst>=raw_best)
            return
        a=output(hist,gen);ck("legal_emission",a not in hist)
        if a[0]<k:j=a[0]
        else:j=next(j for j in range(k) if sum(v==j for v,x in hist)<N)
        opts=[(j,x) for x in range(N) if (j,x) not in hist]
        g=gen+(a,)
        unseen=sum(x not in g for x in opts)
        loc=1+sum(v==j for v,x in hist)
        if loc<=N//4:ck("conditional_unmatched_probability",2*unseen>=len(opts))
        for b in opts:
            u=list(U);u[j]+=b not in g
            dfs(hist+(b,),g,prob/len(opts),tuple(u))
    dfs((),(),Q(1),(0,)*k)
    ck("adversary_probability_total",total==1)
    if k==1:ck("single_unmatched_expectation",EU>=Q(t,2))
    else:ck("product_unmatched_expectation",EU>=Q(t,16))
    ck("conditional_expectation_witness",maxU>=EU)
    records[f"history_{N}_{k}_{policy}"]={"leaves":leaves,"expected_unmatched":str(EU),"largest_unmatched":maxU,"min_leaf_max_regret":minmax}
for pol in range(6):
    check_deletion_game(banks[2,3],1,3,pol)
    check_deletion_game(banks[2,2],2,3,pol)

# Finite exact upper-relaxation controls on three language experts.
# Every point is its full bit pattern on those experts.
points=list(product(range(2),repeat=3))
Fsmall=tuple(sorted(set(tuple(y-x for x,y in zip(a,b)) for a in points for b in points)))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
Dsmall=tuple(sorted(set(minus(f,g) for f in Fsmall for g in Fsmall)))
@lru_cache(None)
def relax(s,u):
    if s==0:return Q(max(u))
    return max((relax(s-1,plus(u,z))+relax(s-1,minus(u,z)))/2 for z in Dsmall)

# At fixed relaxation value, find a rational expert distribution by enumerating
# vertices of a 2D compact polygon. No floating-point LP.
def feasible(s,u):
    v=relax(s,u)
    hps=[(Q(-1),Q(0),Q(0)),(Q(0),Q(-1),Q(0)),(Q(1),Q(1),Q(1))]
    for f in Fsmall:
        hps.append((Q(f[2]-f[0]),Q(f[2]-f[1]),v+f[2]-relax(s-1,plus(u,f))))
    for (a,b,c),(d,e,f) in combinations(hps,2):
        det=a*e-b*d
        if det:
            x,y=(c*e-b*f)/det,(a*f-c*d)/det
            if all(a*x+b*y<=c for a,b,c in hps):return (x,y,1-x-y)
    return None

for s in (1,2,3):
    for u in [(0,a,b) for a in range(-2,3) for b in range(-2,3)]:
        p=feasible(s,u)
        ck("rational_relaxation_feasible",p is not None and min(p)>=0 and sum(p)==1)
        val=relax(s,u)
        ck("zero_completion_guard",val>=max(u))
        for f in Fsmall:
            ck("literal_relaxation_inequality",relax(s-1,plus(u,f))-sum(x*y for x,y in zip(p,f))<=val)
        # Every nonempty available action subset, not just all actions.
        for mask in range(1,1<<len(points)):
            avail=[a for i,a in enumerate(points) if mask>>i&1]
            a=max(avail,key=lambda a:sum(x*y for x,y in zip(p,a)))
            for b in avail:
                ck("deterministic_actual_action",relax(s-1,plus(u,minus(b,a)))<=val)

# Exact moderate deviation estimates: actual binomial probabilities (no float).
for U in range(64,161):
    for v in range(1,U+1):
        s=U%2
        while 256*s*s<v*U:s+=2
        j=(s-(U%2))//2
        ck("moderate_parity_guard",s%2==U%2 and 256*s*s>=v*U and (s<2 or 256*(s-2)*(s-2)<v*U))
        ck("moderate_range_guard",8*j<=U)
        P=Q(comb(U,(U+s)//2),2**U)
        base=Q(comb(U,(U+1)//2),2**U)
        ratio=Q(1)
        for i in range(1,j+1):
            f=Q(U//2-i+1,(U+1)//2+i)
            ck("binomial_ratio_guard",f>=1-Q(4*i,U))
            ratio*=f
        ck("exact_binomial_ratio",P==base*ratio and base>=Q(1,U+1))
        ck("dense_tail_probability",P>=Q(1,(U+1)*2**((v+1)//2+1)))
# A concrete small dense bank (Walsh 8x8, not the general existence proof).
# Enumerate all integer z with l1<=4 and at least one unmatched coordinate.
H=[[(-1)**((i&j).bit_count()%2) for j in range(8)] for i in range(8)]
def bounded_z(n,s):
    if n==0:
        yield ()
        return
    for v in range(-s,s+1):
        for tail in bounded_z(n-1,s-abs(v)):yield (v,)+tail
for z in bounded_z(8,4):
    if -1 not in z:continue
    U=z.count(-1); rows=[sum(x*y for x,y in zip(r,z)) for r in H]
    ck("dense_walsh_parseval",sum(x*x for x in rows)==8*sum(x*x for x in z))
    ck("dense_walsh_witness",256*max(abs(x) for x in rows)**2>=3*U)
print(json.dumps({"checks":dict(sorted(checks.items())),"total":sum(checks.values()),"records":records},indent=2,sort_keys=True))
