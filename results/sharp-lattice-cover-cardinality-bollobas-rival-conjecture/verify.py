#!/usr/bin/env python3
"""Finite exact controls on explicitly specified mathematical lattice examples."""
from itertools import combinations
from collections import Counter, defaultdict
from math import comb
import json

checks = Counter()
stats = Counter()

def ck(name, condition):
    assert condition, name
    checks[name] += 1

def chain(n):
    return [frozenset(range(i+1)) for i in range(n)]

def diamond(m):
    return [frozenset([0])] + [frozenset([0,i]) for i in range(1,m+1)] + [frozenset(range(m+2))]

N5 = [frozenset(x) for x in [[0],[0,1],[0,1,2],[0,3],[0,1,2,3,4]]]

def incidence(points, blocks):
    # Literal point/block orders, with each pair of distinct blocks meeting
    # at most one point. No construction/search for projective planes.
    bottom = [frozenset([0])]
    atoms = [frozenset([0,i]) for i in range(1,points+1)]
    coats = [frozenset([0,points+1+j]+[1+i for i in B])
             for j,B in enumerate(blocks)]
    return bottom+atoms+coats+[frozenset(range(2+points+len(blocks)))]

def concat(A,B):
    # Ordinary ordinal concatenation, identifying the two endpoints.
    s = len(A)-1
    return A + [frozenset(range(s)) | frozenset(s+x for x in row) for row in B[1:]]

def fixture(D, tag):
    n=len(D)
    stats["literal_lattices"] += 1
    stats["fixture_elements"] += n
    # Validate that these given lower sets are indeed the principal ideals
    # of a lattice, for the supplied finite fixtures only.
    ck("distinct_downsets_and_top",len(set(D))==n and D[-1]==frozenset(range(n)))
    bank=set(D)
    for i,R in enumerate(D):
        ck("principal_ideal_self",i in R)
        for j in R:
            ck("principal_ideal_nesting",D[j] <= R)
        for j,S in enumerate(D):
            ck("principal_ideal_meet",R&S in bank)
            ck("principal_ideal_order",(i in S)==(R<=S))
    E=[]
    for y,R in enumerate(D):
        for x in R-{y}:
            iscover=not any(D[x]<D[z]<R for z in R-{y,x})
            if iscover:E.append((x,y))
    stats["literal_covers"] += len(E)
    s=list(map(len,D))
    outs=defaultdict(list)
    for x,y in E:outs[x].append(y)
    for x in range(n):
        bankx=set()
        for y in outs[x]:
            inc=D[y]-D[x]
            ck("positive_gap_and_disjoint_increment",len(inc)==s[y]-s[x] and len(inc)>0 and not(bankx&inc))
            bankx.update(inc)
        ck("local_increment_budget",sum(s[y]-s[x] for y in outs[x])<=n-s[x])
    totalgap=sum(s[y]-s[x] for x,y in E)
    ck("global_increment_budget",totalgap<=n*n)
    for b in range(1,n+1):
        kept=[(x,y) for x,y in E if s[y]-s[x]<=b]
        loss1=len(E)-len(kept)
        ck("large_gap_debits",loss1*b<=n*n)
        for c,R in enumerate(D):
            near=[a for a in R if s[c]-s[a]<=2*b]
            x=min(near,key=s.__getitem__)
            ck("short_comparable_ideal",set(near)&D[x]=={x} and len(near)<=2*b+1)
        inc=defaultdict(list); out=defaultdict(list)
        for x,y in kept:
            inc[y].append(x);out[x].append(y)
        mid=defaultdict(list)
        for v in range(n):
            for a in inc[v]:
                for c in out[v]:
                    ck("two_step_gap",1 <= s[v]-s[a] <= b and 1 <= s[c]-s[v] <= b and s[c]-s[a] == (s[v]-s[a])+(s[c]-s[v]))
                    ck("two_step_actual_comparability",a in D[c] and s[c]-s[a]<=2*b)
                    mid[a,c].append(v)
        M=len(mid)
        T=sum(map(len,mid.values()))
        ck("short_endpoint_bound",M<=2*n*b)
        ck("two_step_degree_identity",T==sum(len(inc[v])*len(out[v]) for v in range(n)))
        pairs=set()
        for (a,c),L in mid.items():
            for v,w in combinations(L,2):
                vw=tuple(sorted((v,w)))
                ck("unique_middle_pair",vw not in pairs and D[v]&D[w]==D[a])
                # All common upper-bounding elements must include c.
                ck("middle_pair_join",all(c in R for R in D if v in R and w in R))
                pairs.add(vw)
        ck("pair_count_bound",len(pairs)<=comb(n,2))
        ck("two_step_cauchy",T*T<=M*(T+n*(n-1)))
        ck("two_step_root_bound",T<=M or (T-M)**2<=M*n*n)
        A={v for v in range(n) if len(out[v])>=len(inc[v])}
        B=set(range(n))-A
        cut=[(x,y) for x,y in kept if x in A and y in B]
        loss2=len(kept)-len(cut)
        summin=sum(min(len(inc[v]),len(out[v])) for v in range(n))
        ck("wrong_incidence_charge",loss2<=summin and summin*summin<=n*T)
        pa=defaultdict(list);pb=defaultdict(list)
        for x,y in cut:pa[x].append(y);pb[y].append(x)
        for nbr in [pa,pb]:
            used=set()
            for L in nbr.values():
                for x,y in combinations(L,2):
                    pair=tuple(sorted((x,y)))
                    ck("bipartite_no_four_cycle",pair not in used)
                    used.add(pair)
        a,d=sorted((len(A),len(B)))
        m=len(cut)
        ck("bipartite_pair_bound",m*m<=d*(m+a*(a-1)))
        ck("bipartite_root_bound",m<=d or (m-d)**2<=a*a*d)
        ck("shore_identity",n**3-8*a*a*d==4*a*a*(d-a)+6*a*(d-a)**2+(d-a)**3>=0)
        if b**5>=n**3 and (b-1)**5<n**3:
            ck("chosen_gap_scale", b**5>=n**3 and b**5<=32*n**3)
            ck("absolute_deletion_power",(loss1+loss2)**5<=5**5*n**7)
            stats["chosen_scale_fixtures"]+=1
        stats["gap_threshold_trials"]+=1
    ck("some_cover_or_singleton",bool(E) or n==1)

def run():
    for n in range(1,23):
        fixture(chain(n),f"chain-{n}")
    for m in range(1,22):
        fixture(diamond(m),f"diamond-{m}")
    fixture(N5,"pentagon")
    # Explicit ten-element order from the A400615 illustrative example.
    fixture(incidence(4,[(0,1),(0,2),(0,3),(1,2,3)]),"ten-element")
    for p in range(3,13):
        fixture(incidence(p,list(combinations(range(p),2))),f"all-two-point-blocks-{p}")
        fixture(incidence(p,[(i,(i+1)%p) for i in range(p)]),f"cycle-blocks-{p}")
        fixture(incidence(p,[(0,i) for i in range(1,p)]),f"star-blocks-{p}")
    for i in range(1,9):
        for j in range(1,8):
            fixture(concat(diamond(i),concat(N5,diamond(j))),f"ordinal-{i}-{j}")
    # Exact purely scalar optimization and rounding controls.
    for n in range(1,1801):
        for a in range(n//2+1):
            d=n-a
            ck("all_scalar_shore_sizes",8*a*a*d<=n**3)
    for n in range(1,30001):
        lo,hi=0,n
        while hi-lo>1:
            mid=(hi+lo)//2
            if mid**5>=n**3:hi=mid
            else:lo=mid
        ck("scalar_gap_ceiling",lo**5<n**3<=hi**5<=32*n**3)
    # The lower construction is checked only through the classical
    # projective-plane size formula, not by generating any finite field.
    for p in range(2,10001):
        u=p*p+p+1;n=2*u+2;e=(p+3)*u
        ck("plane_lattice_scalar_count",e==(p+1)*u+2*u and n==2*u+2)
    return {"schema":"finite-lattice-cover-cardinality-exact-v1",
            "checks":dict(sorted(checks.items())),
            "total_assertions":sum(checks.values()),
            "stats":dict(sorted(stats.items()))}

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
