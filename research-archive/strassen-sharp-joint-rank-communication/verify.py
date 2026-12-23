#!/usr/bin/env python3
"""Replay all-field Strassen base checks with integer arithmetic only."""
from itertools import combinations, permutations, product
from functools import reduce
from operator import mul
from collections import Counter
import json

ST = (
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,1,0,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,0,1,1)),
 ((0,0,0,1),(-1,0,1,0),(1,1,0,0)),
 ((1,1,0,0),(0,0,0,1),(-1,0,1,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)))

def det(A):
    return sum((-1)**sum(pi[i]>pi[j] for i in range(len(pi)) for j in range(i+1,len(pi)))
               * reduce(mul,(A[i][j] for i,j in enumerate(pi)),1)
               for pi in permutations(range(len(A))))

def table(l):
    C=tuple(zip(*(t[l] for t in ST)))
    nr={}
    cert=Counter()
    for d in range(1,5):
        for I in combinations(range(4),d):
            for J in combinations(range(7),d):
                a=det([[C[i][j] for j in J] for i in I])
                assert a in (-1,0,1)
                cert[abs(a)]+=1
                if a:
                    m=sum(1<<j for j in J)
                    nr[m]=max(nr.get(m,0),d)
    rank=tuple(max((v for m,v in nr.items() if m&x==m),default=0) for x in range(128))
    assert rank[127]==4 and all(rank[1<<i]==1 for i in range(7))
    return rank,dict(cert)

def powers_upper(R,a,b,L):
    rr=R**a; LL=L**b
    nums=[0]
    for j in range(1,R):
        target=LL*j**a
        x=0;y=L
        while y-x>1:
            m=(x+y)//2
            if (m**b)*rr>=target:y=m
            else:x=m
        assert y**b*rr>=target and (y-1)**b*rr<target
        nums.append(y)
    nums.append(L)
    return tuple(nums)

def unit_column_certificate(A):
    # Choose one unit pivot in every column. Row order is recorded.
    A=[list(row) for row in A]
    rows=list(range(len(A)))
    for j in range(len(A[0])):
        i=next((k for k in range(j,len(A)) if abs(A[k][j])==1),None)
        assert i is not None
        A[j],A[i]=A[i],A[j];rows[j],rows[i]=rows[i],rows[j]
        r=A[j];sign=r[j]
        for k in range(j+1,len(A)):
            a=A[k][j]*sign
            if a:A[k]=[u-a*v for u,v in zip(A[k],r)]
    return rows[:len(A[0])]

# Row-major A/B and trace-paired output (transposed physical output).
for i,j,h in product(range(4),repeat=3):
    assert sum(a[i]*b[j]*c[h] for a,b,c in ST)==int(i%2==j//2 and h//2==j%2 and h%2==i//2)

ranks=[];minors=[]
for l in range(3):
    rank,c=table(l);ranks.append(rank);minors.append(c)
L=1<<30
a,b=1403,1000
assert 4**a<7**b<4**(2*b)
P=powers_upper(12,a,b,L)
Vs=[tuple(tuple((12//r) if m>>j&1 else 0 for j in range(7))
          for m,r in enumerate(R) if m) for R in ranks]
exact={( (0,0),)*6+((12,12),), ((3,3),)*7}
pairs=[]
for i,j in combinations(range(3),2):
    profiles=Counter(tuple(sorted((min(a,b),max(a,b)) for a,b in zip(U,V)))
                     for U in Vs[i] for V in Vs[j])
    assert sum(profiles.values())==127**2
    assert sum(profiles[k] for k in exact)==8
    best=None
    for prof in profiles:
        if prof in exact:continue
        S=0
        for u,v in prof:
            if not v:continue
            assert 0<=u<=v<=12 and 12%v==0
            S+=P[v]*(2*b*v-a*(v-u))*(12//v)
        margin=24*b*L-S
        assert margin>0,(i,j,prof,margin)
        if best is None or margin<best[0]:best=(margin,prof)

    # Root pair dyads and their second compound have an all-unit minor.
    A=[[ST[k][i][u]*ST[k][j][v] for k in range(7)]
       for u,v in product(range(4),repeat=2)]
    def wedge(l,k,m,u,v):return ST[k][l][u]*ST[m][l][v]-ST[k][l][v]*ST[m][l][u]
    W=[[wedge(i,k,m,u,v)*wedge(j,k,m,h,l) for k,m in combinations(range(7),2)]
       for (u,v),(h,l) in product(combinations(range(4),2),repeat=2)]
    pairs.append(dict(modes=[i,j],distinct_profiles=len(profiles),integer_margin=best,
                      exact_vertex_pairs=sum(profiles[k] for k in exact),
                      dyad_minor_pivot_rows=unit_column_certificate(A),
                      compound_minor_pivot_rows=unit_column_certificate(W)))

report=dict(base_tensor_coefficients=64,total_base_minors=sum(sum(v.values()) for v in minors),
    minors_per_mode=minors,pair_vertices_each=127**2,total_pair_vertices=3*127**2,
    exact_exponent_lower_rational=[a,b],upper_power_denominator=L,
    comparison_denominator=24*b*L,pair_certificate=pairs)
print(json.dumps(report,indent=2,sort_keys=True))
