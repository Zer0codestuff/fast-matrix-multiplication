#!/usr/bin/env python3
"""Exact arithmetic and literal comparator transcripts; no physical sorting kernel."""
from collections import Counter
from fractions import Fraction as Q
import itertools, math, random, json

C=Counter()
R=random.Random(30122026)
def guard(x,key):
    assert x,key
    C[key]+=1
def comps(n):
    for mask in range(1<<(n-1)):
        a=[];prev=0
        for k in range(1,n):
            if mask>>(k-1)&1:a.append(k-prev);prev=k
        yield tuple(a+[n-prev])
def pairs(n):return list(itertools.combinations(range(n),2))
def cmp(x,y):return int(x>y)-int(x<y)
def word(s):return tuple(j for j,a in enumerate(s) for _ in range(a))
def atoms(s):
    out=[]
    for i,a in enumerate(s):
        size=0
        for j in range(i,len(s)):
            size+=s[j]
            w=a*(a-1)//2 if i==j else a*s[j]
            if w:out.append((sum(s)-size,w,size,i,j))
    return out
def phi(s,m):
    n=sum(s)
    return Q(sum(w*pow(c,m) for c,w,_,_,_ in atoms(s)),n**m)
def falling(n,t):
    if n<t:return 0
    return math.prod(range(n-t+1,n+1))
def hg(n,c,t):return Q(falling(c,t),falling(n-2,t))

def graph_trial(s,edges,exhaustive=True):
    n=sum(s); E=set(edges); nbr=[set() for _ in range(n)]
    for i,j in E:nbr[i].add(j);nbr[j].add(i)
    tests=[(u,v,nbr[u]|nbr[v]) for u,v in pairs(n) if (u,v) not in E]
    # Every explicit strict-slot assignment has the same probability.
    perms=set(itertools.permutations(word(s)))
    if not exhaustive:perms=sorted(perms)[:min(5,len(perms))]
    else:perms=sorted(perms)
    observed=0
    for x in perms:
        trans={(u,v):cmp(x[u],x[v]) for u,v in E}
        for u,v,ns in tests:
            i,j=sorted((x[u],x[v]))
            if any(i<=x[z]<=j for z in ns):continue
            observed+=1
            # Actual first transcript admits two weak orders differing only
            # on u,v. Put them into an open subinterval of class i.
            # Their comparisons to every other vertex are identical even
            # when the actual endpoint classes were far apart.
            y=[4*z for z in x]
            y[u]=4*i+1;y[v]=4*i+2
            y2=y[:]; y2[u],y2[v]=y2[v],y2[u]
            guard(all(cmp(y[a],y[b])==w==cmp(y2[a],y2[b]) for (a,b),w in trans.items()),"literal_first_transcript_swap")
            guard(all(cmp(y[a],y[b])==cmp(y2[a],y2[b]) for a,b in pairs(n) if (a,b)!=(u,v)),"literal_only_pair_changes")
            guard(cmp(y[u],y[v])!=cmp(y2[u],y2[v]),"mandatory_pair_witness")
    if exhaustive:
        at=atoms(s)
        val=sum((Q(w,math.comb(n,2))*hg(n,c,len(ns)) for u,v,ns in tests for c,w,_,_,_ in at),Q(0))
        guard(Q(observed,len(perms))==val,"exact_graph_hypergeometric_expectation")
        C["actual_graph_assignments"]+=len(perms)
    C["actual_graph_cases"]+=1

def pivot_case(s,m):
    x=word(s);n=len(x); ps=pairs(n)
    total=0
    for piv in itertools.product(range(n),repeat=m):
        S=set(piv); first={(a,b):cmp(x[a],x[b]) for a,b in ps if a in S or b in S}
        second=[]
        for a,b in ps:
            if (a,b) in first:continue
            # Classifications derived only from comparisons with sampled pivots.
            def compare_to_pivot(u,p):
                if u==p:return 0
                return first[(min(u,p),max(u,p))]*(1 if u<p else -1)
            known=False
            for p in S:
                ca,cb=compare_to_pivot(a,p),compare_to_pivot(b,p)
                if ca!=cb or ca==cb==0:
                    guard(cmp(ca,cb)==cmp(x[a],x[b]),"literal_pivot_certificate")
                    known=True;break
            if not known:second.append((a,b))
        literal=[(a,b) for a,b in ps if not any(min(x[a],x[b])<=x[p]<=max(x[a],x[b]) for p in S)]
        guard(second==literal,"literal_second_batch")
        total+=len(second)
        C["actual_pivot_realizations"]+=1
        C["actual_pivot_second_queries"]+=len(second)
    guard(Q(total,n**m)==phi(s,m),"exact_pivot_proxy")

def analytic():
    # Exhaustive small graph and multiplicity cases, plus random larger cases.
    for n in range(2,5):
        e=pairs(n)
        for mask in range(1<<len(e)):
            E=[e[i] for i in range(len(e)) if mask>>i&1]
            for s in comps(n):graph_trial(s,E)
    for n in (5,6):
        e=pairs(n)
        for j in range(24):
            E=[x for x in e if R.randrange(4)<(j%4)]
            for s in list(comps(n))[::2+(n-5)]:graph_trial(s,E)
    for n in range(2,7):
        for s in comps(n):
            for m in (1,2,3):pivot_case(s,m)

    # Exact guards for the large-complement probability inequality.
    for n in (64,128,256,512,1024,4096,10000,65536):
        for a in range(1,min(4*math.isqrt(n)+2,n//8),max(1,math.isqrt(n)//5)):
            m=12*a+2
            for t in (0,1,a,2*a):
                if t>n//4:continue
                for c in set([4*a,4*a+1,n//2,n//2+1,3*n//4,n-2]):
                    if not (4*a<=c<=n-2):continue
                    guard(falling(c,t)*n**m>=falling(n-2,t)*c**m,"exact_large_complement_bound")

def opt(s):
    n=sum(s); at=atoms(s)
    def derivative_positive(m):
        # F(m+1)-F(m) >= 0
        return sum(w*z*pow(c,m) for c,w,z,_,_ in at)<=n**(m+2)
    a=1;b=1
    while not derivative_positive(b):b*=2
    while a<b:
        x=(a+b)//2
        if derivative_positive(x):b=x
        else:a=x+1
    if a>1:guard(not derivative_positive(a-1),"exact_proxy_opt_left")
    guard(derivative_positive(a),"exact_proxy_opt_right")
    value=Q(n*a)+phi(s,a)
    if n<=12:
        guard(value==min(Q(n*m)+phi(s,m) for m in range(1,n+2)),"literal_proxy_minimum")
    return a,value
def ceilroot3(x):
    a=0;b=x+1
    while a+1<b:
        m=(a+b)//2
        if m*m*m>=x:b=m
        else:a=m
    return b
def ceilroot2(x):
    a=math.isqrt(x);return a+int(a*a<x)
def profiles():
    for n in range(2,10):
        for s in comps(n):opt(s)
    # General profiles, exact optimizer and universal upper.
    for n in (64,128,512,1024,4096,16384):
        for q in sorted(set([2,3,math.isqrt(n)//2,math.isqrt(n),2*math.isqrt(n),n])):
            if not(2<=q<=n):continue
            if q>256 and q!=n:continue
            if q==n and n>512:continue
            bal=tuple(n//q+int(i<n%q) for i in range(q))
            cases=[bal]
            # q-1 singleton, dominant class; and heterogeneous random.
            cases.append((n-q+1,)+(1,)*(q-1))
            for _ in range(3):
                cuts=sorted(R.sample(range(1,n),q-1)) if q>1 else []
                a=tuple(y-x for x,y in zip([0]+cuts,cuts+[n]));cases.append(a)
            if q<=math.isqrt(n):
                ss=max(1,ceilroot3(n*n//(q-1))//4)
                if (q-1)*ss<n:
                    rare=(n-(q-1)*ss,)+(ss,)*(q-1)
                    cases.append(rare)
                    m,v=opt(rare)
                    guard(v*128>=n*min(ceilroot2(n),ceilroot3(n*q)),"exact_rare_frontier_guard")
            for s in cases:
                m,v=opt(s);upper=n*min(ceilroot2(n),ceilroot3(n*q))
                guard(v<=12*upper,"exact_arbitrary_frontier_guard")
                if s==bal and q>=math.isqrt(n):
                    guard(128*v>=n*ceilroot2(n),"exact_balanced_frontier_guard")
                C["physical_profiles"]+=1
    # Finite unordered-order/minimum monotonicity check.
    for s in ((8,2,1,1),(4,3,2,1),(6,2,2,2),(4,1,7,3,2)):
        opts=[(p,*opt(p)) for p in sorted(set(itertools.permutations(s)))]
        B=max(v for p,m,v in opts);M=(B.numerator+B.denominator*sum(s)-1)//(B.denominator*sum(s))
        for p,m,v in opts:
            guard(M>=m and sum(s)*M+phi(p,M)<=3*B,"exact_unordered_common_sample")

def hierarchy(n,q,B,levels):
    assert n%q==0 and B**levels<=q
    m=B**levels; s=n//q
    final=[]
    for j in range(m):final+=[j]*((q//m+int(j<q%m))*s)
    maps=[[0]*n]+[[j//(B**(levels-k)) for j in final] for k in range(1,levels+1)]
    return maps

def nested_trial(n,q,B,levels):
    maps=hierarchy(n,q,B,levels); slots=list(range(n));R.shuffle(slots);s=n//q
    unknown=set(range(n));revealed=set();edges=set();prev={}
    for lev in range(1,levels+1):
        coarse=maps[lev-1];fine=maps[lev]
        by=Counter(coarse[slots[u]] for u in unknown)
        mass=Counter(coarse)
        # Sparse discards are chosen solely from exposed block membership.
        disc={u for u in unknown if 4*by[coarse[slots[u]]]<mass[coarse[slots[u]]]}
        unknown-=disc;revealed|=disc
        U={j:[slots[u] for u in unknown if coarse[slots[u]]==j] for j in set(coarse)}
        # A genuinely adaptive batch chosen by prior literal comparator outcomes.
        e=[]
        for a,b in pairs(n):
            bias=prev.get((min(a,(b+1)%n),max(a,(b+1)%n)),0)
            if R.randrange(100)<(9+3*bias):e.append((a,b))
        for a,b in e:
            for u,v in ((a,b),(b,a)):
                if u not in unknown:continue
                j=coarse[slots[u]]
                if coarse[slots[v]]!=j:continue
                bag=U[j];fine_sizes=Counter(fine[w] for w in bag)
                if v in revealed:
                    p=Q(fine_sizes[fine[slots[v]]],len(bag))
                else:
                    if len(bag)<2:continue
                    p=Q(sum(z*(z-1) for z in fine_sizes.values()),len(bag)*(len(bag)-1))
                guard(p<=Q(4*4,B),"exact_conditional_slot_count")
        mark={u for a,b in e if fine[slots[a]]==fine[slots[b]] for u in (a,b) if u in unknown}
        unknown-=mark;revealed|=mark
        for a,b in e:prev[(a,b)]=cmp(slots[a]//s,slots[b]//s)
        edges.update(e)
        # Check the literal surviving within-block rank permutation invariant.
        groups={}
        for u in unknown:groups.setdefault(fine[slots[u]],[]).append(u)
        for ids in groups.values():
            if len(ids)<2:continue
            shifted=slots[:]
            vals=[slots[u] for u in ids]
            for j,u in enumerate(ids):shifted[u]=vals[(j+1)%len(ids)]
            guard(all(cmp(shifted[a]//s,shifted[b]//s)==c for (a,b),c in prev.items()),"literal_nested_survivor_permutation")
    final=maps[-1]
    mandatory=[(u,v) for u,v in pairs(n) if u in unknown and v in unknown and final[slots[u]]==final[slots[v]]]
    for u,v in mandatory:
        block=final[slots[u]]
        guard(all(not (u in (a,b) and final[slots[a if b==u else b]]==block) and
                  not (v in (a,b) and final[slots[a if b==v else b]]==block) for a,b in edges),"literal_no_prior_within_block")
        low=min(w//s for w in range(n) if final[w]==block)
        y=[4*(w//s) for w in slots]
        y[u]=4*low+1;y[v]=4*low+2
        z=y[:];z[u],z[v]=z[v],z[u]
        guard(all(cmp(y[a],y[b])==c==cmp(z[a],z[b]) for (a,b),c in prev.items()),"literal_nested_adjacent_swap")
    guard(len(mandatory)==sum(math.comb(z,2) for z in Counter(final[slots[u]] for u in unknown).values()),"literal_final_pair_count")
    C["nested_cases"]+=1
    C["nested_survivors"]+=len(unknown)
    C["nested_mandatory_pairs"]+=len(mandatory)

def universal():
    # Entire pair-mass census and exact dyadic tails on diverse small profiles.
    for n in range(2,10):
        for s in comps(n):
            at=atoms(s); running=0
            for z,group in itertools.groupby(sorted(at,key=lambda x:x[2]),lambda x:x[2]):
                running+=sum(row[1] for row in group)
                guard(running<=n*z,"literal_interval_pair_mass")
            for m in (1,2,3,5,8,12):
                P=phi(s,m)
                for L in range(1,m+1):
                    tail=Q(sum(w*c**m for c,w,z,_,_ in at if z*m>n*L),n**m)
                    bound=Q(n*n*(L+2),m*2**(L-1))
                    guard(tail<=bound,"exact_dyadic_tail")
                    if L<=m//2:
                        for k in (m,m+1,2*m,3*m):
                            guard(phi(s,k)>=(P-tail)*Q(m-L,m)**(k-m),"exact_truncated_transfer")
    for n in (64,128,512,1024,4096,16384):
        lg=(2*n-1).bit_length()
        m=ceilroot3((n+lg-1)//lg)
        qs=sorted(set([1,2,3,m,max(2,m//2),2*m,math.isqrt(n)]))
        for q in qs:
            if q>n:continue
            profiles=[tuple(n//q+int(i<n%q) for i in range(q)),((n-q+1,)+(1,)*(q-1))]
            if q>1:
                for _ in range(4):
                    cuts=sorted(R.sample(range(1,n),q-1))
                    profiles.append(tuple(y-x for x,y in zip([0]+cuts,cuts+[n])))
            for s in profiles:
                k,F=opt(s);p=phi(s,m)
                guard(Q(n*m)+p<=32*m*F,"exact_oblivious_profile_ratio")
                C["universal_profiles"]+=1

if __name__=="__main__":
    analytic();profiles();universal()
    for n,q,B,l in ((12,6,2,2),(24,8,2,3),(30,15,3,2),(48,16,2,3),(60,30,3,3),(64,32,2,4)):
        for t in range(30):nested_trial(n,q,B,l)
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
