#!/usr/bin/env python3
"""Exact finite controls for binary full-information abstention proof."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json

counts = Counter()

def check(name, condition):
    assert condition, name
    counts[name] += 1

@lru_cache(None)
def ldim(H, m):
    if not H:
        return -1
    best = 0
    for i in range(m):
        A = tuple(h for h in H if (h >> i) & 1 == 0)
        B = tuple(h for h in H if (h >> i) & 1)
        if A and B:
            best = max(best, 1 + min(ldim(A,m),ldim(B,m)))
    return best

@lru_cache(None)
def soa(H, m, x):
    A = tuple(h for h in H if (h >> x) & 1 == 0)
    B = tuple(h for h in H if (h >> x) & 1)
    g = int(ldim(B,m)>ldim(A,m))
    return g, (A,B)

def run_rule(H,m,xs,I):
    V=H
    out=[]
    for t,x in enumerate(xs):
        g,A=soa(V,m,x)
        if t in I and A[1-g]:
            check("dimension_strict_during_actual_update",ldim(A[1-g],m)<ldim(V,m))
            g=1-g
            V=A[g]
        out.append(g)
    return tuple(out)

def check_cover(H,m,T,xs):
    d=min(ldim(H,m),T)
    if d==0:
        return
    I_bank=[(frozenset(I),F(1,(d+1)*comb(T,j))) for j in range(d+1)
            for I in combinations(range(T),j)]
    check("bank_mass",sum((w for _,w in I_bank),F(0))==1)
    preds=[(run_rule(H,m,xs,I),w) for I,w in I_bank]
    for h in H:
        hpath=tuple((h>>x)&1 for x in xs)
        distances=[(sum(a!=b for a,b in zip(u,hpath)),w) for u,w in preds]
        check("literal_exact_cover",any(gap==0 for gap,_ in distances))
        mass_by_gap=[F(0)]*(T+1)
        for gap,w in distances:
            mass_by_gap[gap]+=w
        mass=F(0)
        for k in range(T+1):
            mass+=mass_by_gap[k]
            check("fractional_path_ball",mass>=F(k+d,16*T)**d)
        # Reconstruct the actual branching proof for each missed-error scale.
        for k in range(T+1):
            b=k//d+1
            leaves=[]
            def visit(V, start, marks, missed):
                wrong=[t for t in range(start,T)
                       if soa(V,m,xs[t])[0]!=hpath[t]]
                if len(wrong)<b:
                    leaves.append((tuple(marks),missed+len(wrong)))
                    return
                check("branch_depth",len(marks)<d)
                for j,t in enumerate(wrong[:b]):
                    g,A=soa(V,m,xs[t])
                    nextV=A[1-g]
                    check("branch_preserves_h",h in nextV and ldim(nextV,m)<ldim(V,m))
                    visit(nextV,t+1,marks+[t],missed+j)
            visit(H,0,[],0)
            check("distinct_branch_leaves",len({I for I,_ in leaves})==len(leaves))
            check("kraft_identity",sum((F(1,b**len(I)) for I,_ in leaves),F(0))==1)
            for I,missed in leaves:
                u=run_rule(H,m,xs,frozenset(I))
                check("branch_actual_miss_count",sum(a!=v for a,v in zip(u,hpath))==missed<=k)
            mass=sum((F(1,(d+1)*comb(T,len(I))) for I,_ in leaves),F(0))
            check("branch_mass_lower",mass>=F(k+d,16*T)**d)

for m in (1,2,3):
    allh=range(1<<m)
    for mask in range(1,1<<(1<<m)):
        H=tuple(h for h in allh if (mask>>h)&1)
        if len(H)==1: continue
        # All paths up to T=3 on 3 points; up to T=5 on smaller universes.
        for T in range(1,(3 if m==3 else 5)+1):
            for xs in product(range(m),repeat=T):
                check_cover(H,m,T,xs)
# Larger ranks and scales, actual deterministic paths.
for m in (4,5,6):
    for H in (tuple(range(1<<m)),tuple([0]+[1<<i for i in range(m)]),
              tuple(h for h in range(1<<m) if h.bit_count()<=2)):
        for j in range(3):
            xs=tuple((i*i+(j+1)*i+j)%m for i in range(7))
            check_cover(H,m,7,xs)

# One-round primal convex-hull minimax vs literal dual endpoints.
for den in range(2,15):
    for i in range(den//2+1):
        c=F(i,den)
        vertices=((F(0),F(1)),(F(1),F(0)),(c,c))
        for a in range(-15,16):
            A=F(a,11)
            for B in (F(0),F(1,7),F(-2,9)):
                val=[max(A+r,B+s) for r,s in vertices]
                for (u,v),(r,s) in combinations(vertices,2):
                    diff=(u-r)-(v-s)
                    if diff:
                        t=(B+s-A-r)/diff
                        if 0<=t<=1:
                            val.append(max(A+r+t*(u-r),B+s+t*(v-s)))
                prim=min(val)
                dual=max((1-p)*A+p*B+min(p,1-p,c)
                         for p in (F(0),c,1-c,F(1)))
                check("literal_one_round_minimax",prim==dual)
        gamma=F(1,2)-c
        for pnum in range(51):
            p=F(pnum,100)
            for a in (0,1):
                check("bayes_disagreement_offset",(1-2*p)*a+max(F(0),p-c)>=gamma*a)

# Mixture supporting inequalities transformed into rational power inequalities.
for den in range(3,34):
    for num in range(1,(den+1)//2):
        c=F(num,den)
        if c>=F(1,2): continue
        r=c/(1-c) # exp(-eta_c)
        a,b=c.numerator,c.denominator
        for qnum in range(101):
            q=F(qnum,100)
            x=1-q+q*r
            y=q+(1-q)*r
            check("exact_mix_support_0",x**(b-a)*y**a<=r**a)
            check("exact_mix_support_1",x**a*y**(b-a)<=r**a)

def hit(p,L,B):
    # Integer-count weighted Bernoulli DP, common denominator p.denominator^t.
    a,b=p.numerator,p.denominator
    state={0:1}
    hitmass=0
    checks=0
    hit_times=[]
    for t in range(1,B+1):
        nxt=Counter()
        newhit=0
        for x,mass in state.items():
            nxt[x-1]+=mass*(b-a)
            if x+1==L:
                newhit+=mass*a
            else:
                nxt[x+1]+=mass*a
            checks+=1
        hitmass=hitmass*b+newhit
        state=nxt
        check("walk_total_mass",sum(state.values())+hitmass==b**t)
        hit_times.append(F(newhit,b**t))
    counts["walk_state_transitions"]+=checks
    return F(hitmass,b**B),hit_times

for den in range(3,16):
    for num in range(1,(den+1)//2):
        c=F(num,den)
        if c>=F(1,2):continue
        mu=1-2*c
        for L in range(1,10):
            cap=(2*L*mu.denominator+mu.numerator-1)//mu.numerator
            u,ut=hit(c,L,cap)
            v,vt=hit(1-c,L,cap)
            factor=(c/(1-c))**L
            check("tilted_probability",v>=F(1,2))
            check("literal_hit_change_measure",u==v*factor and u>=factor/2)
            for r,s in zip(ut,vt):
                check("pointwise_hit_time_change_measure",r==s*factor)
            expect_trunc=F(0)
            for t,pr in enumerate(vt,1):
                expect_trunc+=t*pr
            expect_trunc+=cap*(1-v)
            check("stopped_tilted_mean_guard",mu*expect_trunc<=L)
for ell in range(1,101):
    vals=[(2*j-ell,comb(ell,j)) for j in range(ell+1)]
    e1=F(sum(abs(x)*w for x,w in vals),2**ell)
    e2=F(sum(x*x*w for x,w in vals),2**ell)
    e4=F(sum(x**4*w for x,w in vals),2**ell)
    check("fair_walk_moments",e2==ell and e4<=3*ell**2)
    check("fair_walk_absolute_moment",e1*e1>=F(ell,3))

# Actual comparator star products and payoff identity on all tested transcripts.
for groups in range(1,4):
    for slots in range(1,4):
        m=groups*slots+1
        H=tuple(sorted(sum((0 if j==0 else 1<<(g*slots+j-1))
                           for g,j in enumerate(choice))
                       for choice in product(range(slots+1),repeat=groups)))
        check("literal_star_product_dimension",ldim(H,m)==groups)
        for y in product((0,1),repeat=groups*slots):
            base=sum(y)
            best=min(sum(((h>>i)&1)!=b for i,b in enumerate(y)) for h in H)
            gain=sum(max([0]+[2*y[g*slots+j]-1 for j in range(slots)])
                     for g in range(groups))
            check("literal_star_product_payoff",base-best==gain)
# Actual homogeneous triangular restrictions and shattered ladder lower bound.
for m in range(1,8):
    for a,col in product((0,1),repeat=2):
        rows=[]
        for i in range(m):
            h=sum((a if j<i else 1-a if j==i else col)<<j for j in range(m))
            rows.append(h)
        rows.append((1<<m)-1 if a else 0)
        H=tuple(sorted(rows))
        check("homogeneous_distinct",len(H)==m+1 and len(set(H))==m+1)
        if col==a:
            for i,h in enumerate(rows[:-1]):
                check("literal_star_restriction",(h^rows[-1])==(1<<i))
            check("star_dimension",ldim(H,m)==1)
        else:
            check("ladder_shattered_depth",ldim(H,m)>=(m+1).bit_length()-1)

print(json.dumps({"checks":dict(sorted(counts.items())),
                  "total":sum(counts.values()),
                  "status":"PASS"},sort_keys=True,indent=2))
