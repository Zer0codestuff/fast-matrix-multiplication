#!/usr/bin/env python3
"""Exact finite controls for uniform-ticket speculative verification."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod, lcm
import json
import random

counts=Counter()

def ck(test,label):
    assert test,label
    counts[label]+=1

def words(V,d):
    return product(range(V), repeat=d)

def mass(rows,V,L):
    M={():F(1)}
    for j in range(L):
        for v in words(V,j):
            for t in range(V):
                M[v+(t,)]=M[v]*rows[v][t]
    return M

def budget(p,q,V,L):
    P=mass(p,V,L+1); Q=mass(q,V,L)
    B={():F(1)}
    for j in range(L+1):
        for v in words(V,j):
            for t in range(V):
                z=v+(t,)
                B[z]=min(Q[z],B[v]*p[v][t]) if j<L else F(0)
    d={v:(B[v]/P[v] if P[v] else F(0)) for v in B}
    return P,Q,B,d

def physical_block_kernel(path,p,q,V,L,check=None):
    """Uses only rows along path, including bonus row. Returns stop/ticket law."""
    P=Q=b=F(1)
    profiles=[]
    for j in range(L+1):
        v=path[:j]; prow=p[v]
        qrow=q[v] if j<L else (F(0),)*V
        children=[min(Q*qrow[t],b*prow[t]) if j<L else F(0)
                  for t in range(V)]
        D=[b*prow[t]-children[t] for t in range(V)]
        T=sum(D); A=Q-sum(children)
        hi=b/P if P else F(0)
        low=[children[t]/(P*prow[t]) if P*prow[t] else F(0) for t in range(V)]
        if check:
            PP,QQ,BB,dd=check
            ck((P,Q,b,hi)==(PP[v],QQ[v],BB[v],dd[v]),"physical_path_state")
            for t in range(V):
                z=v+(t,)
                ck(children[t]==BB[z] and low[t]==dd[z],"actual_child_budget")
                ck(D[t]>=0 and D[t]==PP[z]*(hi-low[t]),"local_stop_interval")
            ck(F(0)<=T<=A and T==b-sum(children),"backward_trial_range")
        profiles.append((v,D,T,A,hi,low))
        if j<L:
            t=path[j]; P*=prow[t];Q*=qrow[t];b=children[t]
    reach=F(1);out={}
    for v,D,T,A,hi,low in reversed(profiles):
        if not A:
            ck(reach==0,"unreachable_zero_trial")
            continue
        for t in range(V):
            if reach*D[t]:
                k=(v+(t,),low[t],hi)
                out[k]=reach*D[t]/A
                ck(k[1]<k[2],"positive_ticket_interval")
        reach*=1-T/A
    ck(reach==0 and sum(out.values())==1,"actual_conditional_stop_total")
    return out

def aggregate(p,q,V,L):
    P,Q,B,d=budget(p,q,V,L)
    check=(P,Q,B,d)
    states={};G=defaultdict(F)
    for x in words(V,L):
        if not Q[x]:continue
        states[x]=physical_block_kernel(x,p,q,V,L,check)
        for k,r in states[x].items():
            G[k]+=Q[x]*r
    for j in range(L+1):
        for v in words(V,j):
            for t in range(V):
                z=v+(t,)
                ck(G.get((z,d[z],d[v]),F(0))==B[v]*p[v][t]-B[z],"actual_aggregate_stop")
    ck(sum(G.values())==1,"actual_aggregate_total")
    # Directly resolve the entire joint law of completion and ticket.
    for x in words(V,L+1):
        pp=P[x]
        if not pp:continue
        intervals=[]
        for j in range(1,L+2):
            z=x[:j];lo=d[z];hi=d[z[:-1]]
            if lo==hi:continue
            w=G.get((z,lo,hi),F(0))*pp/P[z]
            ck(w/(hi-lo)==pp,"actual_joint_ticket_density")
            intervals.append((lo,hi))
        intervals.sort()
        ck(intervals[0][0]==0 and intervals[-1][1]==1 and
           all(a[1]==b[0] for a,b in zip(intervals,intervals[1:])),
           "actual_ticket_partition")
    return G,states,check

def verify_selected(W,check,V,L,K=None):
    P,Q,B,d=check
    ck(sum(W.values())==1,"actual_selected_total")
    A=defaultdict(F)
    for z,w in W.items():
        for j in range(1,len(z)):
            A[z[:j]]+=w
    for x in words(V,L+1):
        r=sum(w*P[x]/P[z] for z,w in W.items()
              if w and x[:len(z)]==z)
        ck(r==P[x],"actual_selected_completion")
    for j in range(1,L+1):
        for v in words(V,j):
            if K is not None:
                exact=P[v]*(1-(1-d[v])**K)
                ck(A[v]==exact,"actual_selected_prefix_mass")
                c=1-(1-F(1,K))**K
                ck(A[v]>=c*P[v]*min(F(1),K*d[v]),"pointwise_competitive_ratio")
                ck(A[v]<=1-(1-Q[v])**K,"actual_coverage_guard")
            else:
                ck(A[v]==B[v],"actual_selected_single_budget")
    return sum(A.values())

def winner_formula(G,K):
    W=defaultdict(F)
    for (z,l,h),w in G.items():
        W[z]+=w*((1-l)**K-(1-h)**K)/(h-l)
    return W

def poly_mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

@lru_cache(maxsize=None)
def exact_winner_probs(intervals):
    """Conditional independent uniform race, literal piecewise integral."""
    endpoints=sorted(set(t for i in intervals for t in i))
    out=[F(0)]*len(intervals)
    for idx,(l,h) in enumerate(intervals):
        for a,b in zip(endpoints,endpoints[1:]):
            if a<l or b>h:continue
            mid=(a+b)/2;poly=[1/(h-l)]
            for j,(u,v) in enumerate(intervals):
                if idx==j:continue
                if mid<=u:continue
                if mid>=v:
                    poly=[F(0)];break
                poly=poly_mul(poly,[v/(v-u),-1/(v-u)])
            out[idx]+=sum(c*(b**(k+1)-a**(k+1))/F(k+1)
                          for k,c in enumerate(poly))
    ck(all(w>=0 for w in out) and sum(out)==1,"exact_conditional_race")
    return tuple(out)

def actual_tuple_race(Glist):
    W=defaultdict(F)
    for picks in product(*(tuple(g.items()) for g in Glist)):
        ks=[k for k,w in picks];weight=prod(w for k,w in picks)
        wins=exact_winner_probs(tuple((l,h) for z,l,h in ks))
        for (z,l,h),a in zip(ks,wins):
            W[z]+=weight*a
    return dict((z,w) for z,w in W.items() if w)

def race_oracle_guards(p,q,V,L,check):
    P,Q,B,d=check
    for j in range(L+1):
        for v in words(V,j):
            if not Q[v]:continue
            w=B[v]/Q[v]
            qv=q[v] if j<L else (F(0),)*V
            wp=[w*x for x in p[v]]
            s=sum(min(a,b) for a,b in zip(qv,wp))
            stop=[max(F(0),b-a) for a,b in zip(qv,wp)]
            ck(sum(stop)+s+1-w==1,"race_actual_one_step")
            A=Q[v]-sum(B[v+(t,)] for t in range(V))
            ck(A==Q[v]*(1-s),"race_actual_reach")
            for t in range(V):
                ck(stop[t]*Q[v]==B[v]*p[v][t]-B[v+(t,)],"race_stop_outcome")
                if s<1:
                    ck(stop[t]/(1-s)==
                       (B[v]*p[v][t]-B[v+(t,)])/A,"race_conditional_equivalence")
            if s<1:
                ck(A/(1-s)==Q[v] and A*w/(1-s)==B[v],"race_amortized_attempts")
            for cap in (1,2,7,30):
                ck(A*s**cap<=Q[v]/(cap+1),"race_exact_cap_tail")

def sample_frac(probs,rng):
    den=lcm(*(x.denominator for x in probs))
    r=rng.randrange(den)
    for t,p in enumerate(probs):
        r-=p.numerator*(den//p.denominator)
        if r<0:return t
    raise AssertionError("invalid row")

def actual_reference(p,q,V,L,paths,rng):
    """One-pass dense exact-rational reference with lazy ticket comparison."""
    states=[]
    for x in paths:
        G=physical_block_kernel(x,p,q,V,L)
        items=list(G)
        states.append(items[sample_frac(list(G.values()),rng)])
    bits=[0]*len(states);d=1
    while True:
        if len(states)==1:return states[0][0]
        lo=[a+(b-a)*F(i,d) for (z,a,b),i in zip(states,bits)]
        hi=[a+(b-a)*F(i+1,d) for (z,a,b),i in zip(states,bits)]
        for i in range(len(bits)):
            if all(hi[i]<=lo[j] for j in range(len(bits)) if i!=j):
                return states[i][0]
        bits=[2*x+rng.randrange(2) for x in bits];d*=2

def random_rows(V,L,rng,positive=False):
    R={}
    for j in range(L+1):
        for v in words(V,j):
            row=[rng.randrange(1 if positive else 0,8) for t in range(V)]
            if not sum(row):row[0]=1
            R[v]=tuple(F(x,sum(row)) for x in row)
    return R

def root_prob(z,i,d):
    if len(z)>=d:return F(int(z[:d]==i))
    return F(1,2**(d-len(z))) if i[:len(z)]==z else F(0)

def teacher_family(d,K,L,e):
    roots=list(words(2,d));q={};p={}
    for j in range(L+1):
        for v in words(2,j):
            if j<d:q[v]=p[v]=(F(1,2),F(1,2))
            elif j==d:
                q[v]=(1-F(1,K),F(1,K));p[v]=(e,1-e)
            else:
                q[v]=(1-e,e)
                p[v]=(e,1-e) if j==d+1 and v[-1]==1 else (1-e,e)
    teachers={}
    for i in roots:
        pi=dict(p);pi[i+(1,)]=(1-e,e);teachers[i]=pi
    return roots,q,p,teachers

def from_leaf_law(R,V,L):
    M=defaultdict(F)
    for x,w in R.items():
        for j in range(L+1):
            M[x[:j]]+=w
    q={}
    for j in range(L+1):
        for v in words(V,j):
            q[v]=tuple(M[v+(t,)]/M[v] for t in range(V)) if j<L and M[v] else (F(1,V),)*V
    return q,M

def barrier_case(d,K,L,e,physical=False):
    roots,q,p0,teachers=teacher_family(d,K,L,e)
    m=len(roots);leaves=list(words(2,L));Q=mass(q,2,L)
    ck(all(min(row)>0 for model in [q,p0,*teachers.values()] for row in model.values()),
       "strictly_positive_binary_rows")
    full={i:i+(1,)+(0,)*(L-d-1) for i in roots}
    R={i:defaultdict(F) for i in roots}
    B={i:F(0) for i in roots};union=total=F(0)
    a0=defaultdict(F);ai=defaultdict(F);means=defaultdict(F);rootlaws=defaultdict(F)
    if physical:
        G0,S0,H0=aggregate(p0,q,2,L)
        SS={i:aggregate(pi,q,2,L)[1] for i,pi in teachers.items()}
    for slate in product(leaves,repeat=K):
        w=prod(Q[x] for x in slate);total+=w
        mask={x[:d] for x in slate if x[d]==1}
        if mask:union+=w
        seen={x[:j] for x in slate for j in range(L+1)}
        for i in roots:
            pi=teachers[i]
            actual_changed=any(p0[v]!=pi[v] for v in seen)
            ck(actual_changed==(i in mask),"actual_binary_tape_indistinguishability")
            if i in mask:B[i]+=w
            chosen=full[i] if full[i] in slate else slate[0]
            R[i][chosen]+=w
        if physical:
            W0=actual_tuple_race([S0[x] for x in slate])
            for i in roots:
                bi=sum(zp*root_prob(z,i,d) for z,zp in W0.items())
                rootlaws[("base",i)]+=w*bi
                if i in mask:a0[i]+=w*bi
                Wi=actual_tuple_race([SS[i][x] for x in slate])
                ci=sum(zp*root_prob(z,i,d) for z,zp in Wi.items())
                rootlaws[("good",i)]+=w*ci
                if i in mask:ai[i]+=w*ci
                else:ck(ci==bi,"actual_completed_root_same_unseen")
                means[i]+=w*sum(zp*(len(z)-1) for z,zp in Wi.items())
    c=1-(1-F(1,K))**K
    ck(total==1 and union==c,"actual_binary_union")
    optlo={}
    for i in roots:
        ck(B[i]==1-(1-F(1,m*K))**K,"actual_binary_coverage")
        pi=teachers[i];r,RM=from_leaf_law(R[i],2,L)
        nu=1-(1-Q[full[i]])**K
        ck(sum(R[i].values())==1 and R[i][full[i]]==nu and nu<=F(1,m),"actual_selector_law")
        P=mass(pi,2,L+1)
        for j in range(d+1):
            v=full[i][:j]
            ck(RM[v]>=Q[v]==P[v],"actual_selector_short_ancestors")
        for j in range(d+1,L+1):
            v=full[i][:j]
            ck(RM[v]>=nu and P[v]<=F(1,m),"actual_selector_long_ancestors")
        G,S,H=aggregate(pi,r,2,L)
        WR=winner_formula(G,1)
        accepted=verify_selected(WR,H,2,L)
        optlo[i]=(L-d)*nu*(1-e)**(L-d)
        ck(accepted>=optlo[i],"actual_omniscient_feasible_lower")
        for j in range(d,L+1):
            v=full[i][:j]
            ck(H[2][v]>=nu*(1-e)**(L-d),"actual_omniscient_prefix_lower")
    if physical:
        ck(sum(a0.values())<=c,"actual_universal_baseline_quotas")
        for i in roots:
            ck(rootlaws[("base",i)]==rootlaws[("good",i)]==F(1,m) and ai[i]==a0[i],
               "actual_universal_hidden_row_invariance")
        i=min(roots,key=lambda i:a0[i])
        ck(a0[i]<=c/m and means[i]<=d+1+L*(c/m+(K+2)*e),
           "actual_adversarial_acceptance_upper")
    return {"d":d,"K":K,"L":L,"leaf_slates":len(leaves)**K,"epsilon":str(e),
            "union":str(union),"physical_ticket_slates":physical}

def main():
    rng=random.Random(101173)
    trials=[]
    for v,l,tr in ((2,1,10),(2,2,12),(2,3,7),(3,1,7),(3,2,4)):
        for t in range(tr):
            p=random_rows(v,l,rng,positive=(t%3==0))
            q=random_rows(v,l,rng,positive=(t%3==1))
            if t==0:q=dict(p)
            G,S,H=aggregate(p,q,v,l)
            race_oracle_guards(p,q,v,l,H)
            for k in (1,2,3,4,8):
                W=winner_formula(G,k)
                accepted=verify_selected(W,H,v,l,k)
                if p==q:ck(accepted==l,"identical_models_full_acceptance")
                if (l<=2 and v==2 and k in (2,3) and t<5) or (l==1 and k==2 and t<2):
                    literal=actual_tuple_race([G]*k)
                    ck(literal==dict((z,w) for z,w in W.items() if w),
                       "literal_multi_ticket_integration")
            for rep in range(3):
                paths=rng.choices(list(S),k=3)
                # Path list is just a physical supported fixture; no statistical assertion.
                z=actual_reference(p,q,v,l,paths,rng)
                ck(any(z[:-1]==x[:len(z)-1] for x in paths),"actual_reference_prefix")
            trials.append((v,l,len(G)))
    cases=[barrier_case(d,k,l,e,physical)
           for d,k,l,e,physical in [(1,2,3,F(1,13),True),(1,3,3,F(1,17),False),
                                    (2,2,4,F(1,19),False),(2,3,4,F(1,23),False),
                                    (3,2,5,F(1,29),False)]]
    for k in (2,3,4,8,16,32):
        c=1-(1-F(1,k))**k
        for d in range(2,21):
            m=2**d;L=m*m*(d+1);e=F(1,m**4*L*L)
            lo=(L-d)*(1-L*e)*(1-L*e-F(k-1,2*k*m))/m
            hi=d+2+L*(c/m+(k+2)*e)
            ck(lo>0 and hi/lo<=c+F(6,m),"exact_asymptotic_gap_guard")
    out={"status":"PASS","counts":dict(sorted(counts.items())),"total":sum(counts.values()),
         "single_and_ticket_cases":trials,"binary_barrier_cases":cases,
         "arithmetic":"stdlib Fraction; physical conditional kernels and piecewise ticket integrals"}
    print(json.dumps(out,sort_keys=True,indent=2))

if __name__=="__main__":
    main()
