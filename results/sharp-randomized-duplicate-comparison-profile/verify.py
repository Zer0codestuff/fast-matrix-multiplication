#!/usr/bin/env python3
"""Exact finite audits for the homogeneous repetition comparison theorem."""
from itertools import permutations, combinations
from math import comb, factorial
from fractions import Fraction as F
from functools import cmp_to_key
from collections import Counter
import json
import random

checks = Counter()
def check(name, cond):
    if not cond:
        raise AssertionError(name)
    checks[name] += 1

# Actual fixed matching adjacency counts, and fixed forest co-block counts.
for n in range(2, 9):
    perms = list(permutations(range(n)))
    for a in range(1, n//2+1):
        m = [(2*j,2*j+1) for j in range(a)]
        count = sum(all(abs(p[x]-p[y]) == 1 for x,y in m) for p in perms)
        check("fixed_matching_probability", count == 2**a*factorial(n-a))
        check("matching_upper", F(count, factorial(n)) <= F(4,n)**a)
    for b in range(1,n+1):
        for a in range(1,n//4+1):
            forests = [[(2*j,2*j+1) for j in range(a)],
                       [(j,j+1) for j in range(a)],
                       [(0,j+1) for j in range(a)]]
            for e in forests:
                count = sum(all(p[x]//b == p[y]//b for x,y in e) for p in perms)
                check("forest_probability_bound", F(count,factorial(n)) <= F(2*b,n)**a)

# Exact negative hypergeometric prefix-gap sum and v+1 gap marginals.
for N in range(1, 15):
    for R in range(1,N+1):
        cc = list(combinations(range(1,N+1),R))
        gapcounts = [Counter() for _ in range(R+1)]
        for a in cc:
            g = [a[0]-1] + [a[i+1]-a[i]-1 for i in range(R-1)] + [N-a[-1]]
            check("spacing_sum", sum(g)==N-R and min(g)>=0)
            for i,v in enumerate(g):
                gapcounts[i][v]+=1
        for g in range(N-R+1):
            val=comb(N-g-1,R-1)
            for j in range(R+1):
                check("uniform_spacing_marginal",gapcounts[j][g]==val)
                check("spacing_point_upper",F(gapcounts[j][g],len(cc))<=F(R,N))
        for l in range(0,R+1):
            # For each sample the number of prefix lengths with <=l marks is
            # exactly the (l+1)-st location, or N+1.
            total=sum(a[l] if l<R else N+1 for a in cc)
            expect=F((l+1)*(N+1),R+1) if l<R else F(N+1)
            check("literal_prefix_sum",F(total,len(cc))==expect)
            # Direct hypergeometric count over each prefix length, not only
            # the closed formula.
            literal=0
            for g in range(N+1):
                literal+=sum(comb(g,k)*comb(N-g,R-k)
                             for k in range(min(g,R,l)+1)
                             if 0<=R-k<=N-g)
            check("hypergeometric_sum",literal==total)

# Full repeated-block samples: birthday and triple, plus every gap location.
for d in range(1,6):
    for s in range(2,7):
        b=d*s
        if b>14:
            continue
        for v in range(1,b+1):
            cc=list(combinations(range(b),v))
            anypair=anytri=0
            adjacent=[0]*(v-1)
            for a in cc:
                counts=Counter(x//s for x in a)
                anypair+=max(counts.values())>=2
                anytri+=max(counts.values())>=3
                for j in range(v-1):
                    adjacent[j]+=a[j]//s==a[j+1]//s
            check("birthday_union",F(anypair,len(cc))<=F(comb(v,2)*d*comb(s,2),comb(b,2)))
            if b>=3:
                check("triple_union",F(anytri,len(cc))<=F(comb(v,3)*d*comb(s,3),comb(b,3)))
            else:
                check("triple_union",anytri==0)
            for val in adjacent:
                check("same_class_adjacent_marginal",F(val,len(cc))<=F(v,d))

# Exact arbitrary rank layouts of repeated homogeneous classes and singles.
def layouts(n,d,s):
    for starts in combinations(range(n-d*s+d),d):
        marks=set(starts)
        vals=[]
        for j in range(n-d*s+d):
            vals += [j]*(s if j in marks else 1)
        assert len(vals)==n
        yield tuple(vals)

def window_counts(vals, r, ell):
    n=len(vals)
    A=B=C=0
    count=0
    paircapture=Counter()
    for sample in combinations(range(n),r):
        ys=[]
        for j in range(r):
            win=[sample[(j+k)%r] for k in range(ell)]
            y=sum(vals[x]==vals[z] for x,z in combinations(win,2))
            ys.append(y)
            for x,z in combinations(sorted(win),2):
                if vals[x]==vals[z]:
                    paircapture[(x,z)]+=1
        a=sum(ys)
        A+=a; B+=sum(y*y for y in ys); C+=a*a
        count+=1
        if n<=6:
            check("literal_two_windows",sum((x+y)**2 for x in ys for y in ys)==2*r*sum(y*y for y in ys)+2*a*a)
    check("sample_count",count==comb(n,r))
    return A,B,C,count,paircapture

for n in range(2,10):
    for s in range(2,n+1):
        for d in range(1,n//s+1):
            P=d*comb(s,2)
            for vals in layouts(n,d,s):
                for r in range(2,n+1):
                    for ell in range(2,r+1):
                        A,B,C,num,pc=window_counts(vals,r,ell)
                        for pair,count in pc.items():
                            check("literal_pair_window_upper",F(count,num*r)<=F(r,n)**2*F(ell,r))
                        for w in (1,2,4):
                            EX=F(w*A,num*r)
                            EX2=F(w*B,num*r)+F(w*(w-1)*C,num*r*r)
                            ub=w*P*F(r,n)**2*F(ell,r)
                            alpha=F(r*s,n); p=F(ell,r)
                            check("mean_upper", EX<=ub)
                            check("moment_cauchy", EX2>=EX**2)
                            if ell==r or ell>=4+8*alpha:
                                check("mean_lower", EX>=F(w*P*r*(r-1)*ell,4*n*(n-1)*r))
                            charge=ub*(1+w*p+alpha*(1+w*p)+alpha*ell)+ub**2
                            check("moment_resource_bound", EX2<=100*charge)

# Physical comparison code for rank windows: BFPRT-style rank selection,
# target-rank recursion and actual equality-returning key comparisons.
class Hit(Exception):
    def __init__(self,a,b): self.a=a;self.b=b
class Comparator:
    def __init__(self, vals, strict):
        self.vals=vals;self.strict=strict;self.c=0
    def cmp(self,a,b):
        if a==b:return 0
        self.c+=1
        x,y=self.vals[a],self.vals[b]
        if x==y:
            if not self.strict: raise Hit(a,b)
            return (a>b)-(a<b)
        return (x>y)-(x<y)
    def sort(self,a):return sorted(a,key=cmp_to_key(self.cmp))

def select(a,k,cmp):
    if len(a)<=5:return cmp.sort(a)[k]
    med=[cmp.sort(a[i:i+5])[len(a[i:i+5])//2] for i in range(0,len(a),5)]
    pivot=select(med,len(med)//2,cmp)
    less=[];greater=[]
    for x in a:
        if x==pivot:continue
        (less if cmp.cmp(x,pivot)<0 else greater).append(x)
    if k<len(less):return select(less,k,cmp)
    if k==len(less):return pivot
    return select(greater,k-len(less)-1,cmp)

def multisplit(a,cuts,cmp):
    cuts=sorted(set(k for k in cuts if 0<k<len(a)))
    if not cuts:return list(a)
    k=cuts[len(cuts)//2]; pivot=select(a,k,cmp)
    l=[];r=[pivot]
    for x in a:
        if x==pivot:continue
        (l if cmp.cmp(x,pivot)<0 else r).append(x)
    assert len(l)==k
    return multisplit(l,[z for z in cuts if z<k],cmp)+multisplit(r,[z-k for z in cuts if z>k],cmp)

def trial(vals,sample,ell,starts,strict):
    c=Comparator(vals,strict)
    r=len(sample)
    cuts=set()
    for j in starts:
        cuts.add(j);cuts.add((j+ell)%r)
    try:
        split=multisplit(list(sample),cuts,c)
        wins=[]
        for j in starts:
            win=[split[(j+k)%r] for k in range(ell)]
            wins.append(c.sort(win))
            for a,b in zip(wins[-1],wins[-1][1:]):
                c.cmp(a,b)
        return None,wins,c.c
    except Hit as h:
        return (h.a,h.b),None,c.c

rng=random.Random(42607)
cases=0
for n in range(2,101):
    for repeat in range(12):
        s=rng.randrange(2,n+1); d=rng.randrange(1,n//s+1)
        vals=[j for j in range(d) for _ in range(s)]+list(range(d,d+n-d*s))
        renames=list(range(d+n-d*s));rng.shuffle(renames)
        vals=[renames[x] for x in vals];rng.shuffle(vals)
        r=rng.randrange(2,n+1);ell=rng.randrange(2,r+1)
        sample=rng.sample(range(n),r)
        starts=[rng.randrange(r) for _ in range(rng.randrange(1,8))]
        strict,wins,cost=trial(vals,sample,ell,starts,True)
        ordered=sorted(sample,key=lambda x:(vals[x],x))
        expected=[sorted([ordered[(j+k)%r] for k in range(ell)],key=lambda x:(vals[x],x)) for j in starts]
        check("strict_window_membership",strict is None and wins==expected)
        hit,actual,cost=trial(vals,sample,ell,starts,False)
        if hit is not None:
            check("actual_witness",hit[0]!=hit[1] and vals[hit[0]]==vals[hit[1]])
        else:
            check("no_missed_window_witness",all(len({vals[x] for x in w})==len(w) for w in expected))
            check("actual_window_membership",actual==expected)
        cases+=1

out={"algorithm":"homogeneous-repetition comparison profile", "checks":dict(sorted(checks.items())),
     "total_exact_checks":sum(checks.values()),"physical_comparison_cases":cases,
     "scope":"integer/Fraction counts and actual comparison samples; not a runtime benchmark"}
print(json.dumps(out,sort_keys=True,indent=2))
