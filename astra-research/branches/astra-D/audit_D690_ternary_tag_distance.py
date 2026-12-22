"""Finite exact replay of tag-only MDS distance and signed integer cancellation."""
from itertools import product,combinations,combinations_with_replacement
from functools import reduce
from operator import xor
import json

P=0b10011
def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1
        if a&16:a^=P
        b>>=1
    return v
M=[[mul(a,b) for b in range(16)] for a in range(16)]
assert all(len(set(M[a]))==16 for a in range(1,16))
out=[]
for k in (3,4,5,6,8):
    tags=list(range(16))
    def tag(g):
        powers=[1]
        for j in range(1,k):powers.append(M[g][powers[-1]])
        y=0
        for z in range(2*k):
            v=0
            for b in reversed(powers):v=M[v][z]^b
            y|=v<<(4*z)
        return y
    T=[tag(g) for g in tags]
    exact=0
    for s in range(1,k+1):
        for I in combinations(range(len(tags)),s):
            assert reduce(xor,(T[j] for j in I)).bit_count()>=k+1
            exact+=1
    d=(k+1).bit_length()-1
    l=3*d+1
    # Analytic relation requires every triple of surviving node monomials to
    # omit a bit; verify those signed sums by their actual integer support.
    D=[x for x in range(1<<l) if x.bit_count()<=d]
    counts={}
    for F in combinations_with_replacement(D,3):
        q=F[0]|F[1]|F[2]
        if q not in counts:
            counts[q]=sum((-1)**x.bit_count() for x in range(1<<l) if x & q == q)
        assert counts[q]==0
    out.append(dict(K='GF(16) tag basis, Z stencil',k=k,tag_tests=exact,
                    signed_integer_distinct_monomial_checks=len(counts)))
print(json.dumps(out,indent=2))
