#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb
from itertools import combinations
import json
counts={}
def check(k,condition,n=1):
    assert condition,k
    counts[k]=counts.get(k,0)+n
def walsh_raw(a):
    return [sum((-1)**((i&j).bit_count()%2)*x for j,x in enumerate(a)) for i in range(len(a))]
for s in [2,4,8,16]:
    n=s*s
    v=[Q(int(i%s==0)) for i in range(n)]
    for t in range(1,13):
        v=[x/s for x in walsh_raw(v)]  # input norm sqrt(s), normalization by sqrt(s) tracked.
        support=[i for i,x in enumerate(v) if x]
        desired=list(range(s)) if t%2 else [i*s for i in range(s)]
        check("literal_alternating_support",support==desired,n)
        check("unchanged_nonzero_amplitude",all(v[i]==1 for i in support),s)
        check("literal_conserved_energy",sum(x*x for x in v)==s)
        for k in sorted({1,2,min(4,n//2),n//2}):
            p=Q(comb(n-s,k),comb(n,k)) if k<=n-s else Q(0)
            p2=Q(1)
            for i in range(k):
                p2*=Q(n-i-s,n-i)
            check("hypergeometric_omit_product",p==p2)
            check("combined_sign_event_exact_probability",p*Q(1,2**(t*s))==Q(comb(n-s,k),comb(n,k)*2**(t*s)))
            if n<=16 and k<=4:
                omit=[J for J in combinations(range(n),k) if not any(i in support for i in J)]
                check("literal_omitted_sample_count",len(omit)==comb(n-s,k))
                for J in omit:
                    check("actual_zero_sketch",sum(v[i]**2 for i in J)==0)
print(json.dumps({"schema":"walsh-arbitrary-layer-exact-controls-v1","counts":dict(sorted(counts.items())),"total":sum(counts.values()),"scope":"exact finite character and sample-count identities only"},sort_keys=True,indent=2))
