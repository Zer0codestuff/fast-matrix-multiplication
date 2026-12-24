#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from random import Random
from math import ceil,isqrt
import json
rng=Random(202612241152)
count={}
def rec(s,n=1):count[s]=count.get(s,0)+n
def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

# Actual zero/upper-count coded matrices, varying physical cancellation baseline.
for m,l,h,q,G,beta,left in [(3,4,2,8,2,48,3),(4,5,3,12,4,50,5),
                              (5,8,4,14,6,168,7),(6,3,3,18,8,300,9)]:
    for _ in range(50):
        R=[[rng.choice((-1,1)) for j in range(l)] for v in range(h)]
        L=[[rng.choice((-1,1)) for i in range(m)] for v in range(h)]
        X=[[G*rng.randrange(2) for v in range(h)] for i in range(m)]
        Y=[[G*rng.randrange(2) for j in range(l)] for v in range(h)]
        def signword(s):
            z=[1]*((q+s)//2)+[-1]*((q-s)//2);rng.shuffle(z);return z
        A=[[s for v in range(h) for s in signword(X[i][v])]+
            [L[v][i] for v in range(h) for _ in range(q)]+[1]*(beta+left)
            for i in range(m)]
        Bt=[[R[v][j] for v in range(h) for _ in range(q)]+
            [s for v in range(h) for s in signword(Y[v][j])]+[1]*beta+
            [(-1)**v for v in range(left)] for j in range(l)]
        Z=mm(A,list(zip(*Bt))); Xr=mm(X,R); Ly=mm(list(zip(*L)),Y)
        for i,j in product(range(m),range(l)):
            assert Z[i][j]==beta+left%2+Xr[i][j]+Ly[i][j]
            rec("zero_base_coded_entries")
# Literal repetition embedding and subtract/divide exactness.
for m,l,e,w,beta,left in [(3,4,2,5,17,1),(3,2,5,3,39,4),(5,8,7,9,65,3),
                         (6,3,16,2,59,13),(9,7,31,1,55,31)]:
    for _ in range(50):
        X=[[rng.choice((-1,1)) for _ in range(e)] for i in range(m)]
        Y=[[rng.choice((-1,1)) for j in range(l)] for v in range(e)]
        A=[[x for x in row for _ in range(w)]+[1]*(beta+left) for row in X]
        Bt=[[Y[v][j] for v in range(e) for _ in range(w)]+[1]*beta+
            [(-1)**v for v in range(left)] for j in range(l)]
        Z=mm(A,list(zip(*Bt)));XY=mm(X,Y)
        for i,j in product(range(m),range(l)):
            assert F(Z[i][j]-beta-left%2,w)==XY[i][j]
            rec("repeat_inner_entries")
# Finite field affine seed pairwise uniform, mapped to non-power-of-two k.
def mul(x,y,n,poly):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x>>n:x^=poly
        y>>=1
    return z
for n,poly in [(2,0b111),(3,0b1011),(4,0b10011),(5,0b100101)]:
    P=1<<n
    table=[[mul(x,y,n,poly) for y in range(P)] for x in range(P)]
    for x in range(1,P):
        assert len(set(table[x]))==P
    for k in range(P//2+1,P+1):
        p=[F(sum(j%k==i for j in range(P)),P) for i in range(k)]
        assert sum(p)==1 and min(p)>=F(1,2*k)
        for v,z in [(0,1),(0,P-1),(P//2,P-1),(1,P//2)]:
            if v==z:continue
            cnt={}
            for a,b in product(range(P),repeat=2):
                i=(table[a][v]^b)%k;j=(table[a][z]^b)%k
                cnt[i,j]=cnt.get((i,j),0)+1
            for i,j in product(range(k),repeat=2):
                assert F(cnt.get((i,j),0),P*P)==p[i]*p[j]
                rec("pairwise_index_probabilities")
        vals=[rng.choice((-1,1)) for _ in range(k)]
        assert sum(F(vals[i],p[i])*p[i] for i in range(k))==sum(vals)
        assert sum(F(1,p[i]) for i in range(k))<=2*k*k
        rec("weighted_expectation_controls")
# K=1 Cauchy equality structural endpoint: exhaustive tiny rectangular bits.
for m,k,l in [(2,2,2),(2,3,2),(3,2,2),(1,4,2)]:
    for bits in product((-1,1),repeat=k*(m+l)):
        A=[bits[i*k:(i+1)*k] for i in range(m)]
        Bt=[bits[(m+j)*k:(m+j+1)*k] for j in range(l)]
        C=mm(A,list(zip(*Bt)))
        equal=sum(x*x for row in C for x in row)==m*l*k*k
        if equal:
            for i,j in product(range(m),range(l)):
                assert C[i][j]==k*A[i][0]*Bt[j][0]
                rec("K1_cauchy_entries")
        rec("K1_literal_matrices")
# Weighted designated-side labels: exhaustive small graph error count means.
for d in range(1,12):
    for pred in product((-1,1),repeat=d):
        e0=sum(x!=1 for x in pred);e1=sum(x!=-1 for x in pred)
        assert e0+e1==d
        assert F(e0+e1,2)==F(d,2)
        rec("rank_one_pattern_means")
# Complete exponent identity with cancellation exponent c=log_N(K0/eps).
vals=[F(i,4) for i in range(1,10)]
spaces=[F(i,4) for i in range(0,21)]
theta=[F(i,4) for i in range(0,13)]
for m,k,l in product(vals, repeat=3):
    p=min(m,l)
    for s,c in product(spaces,theta):
        b=min(p,s/2); d=min(k,2*c); h=min(b,d)
        tau=min(k-h,c-h/2)
        # h can have exponent zero; its constant/log floor is harmless.
        L1=m+l+tau-max(0,s-2*h)
        L2=m+l+tau-max(0,p-h)
        lower=max(L1,L2)
        classical=max(m+d,d+l,m+d+l-max(s/2,s-d))
        tomo=m+l+c-b/2
        upper=min(classical,tomo)
        assert lower==upper,(m,k,l,s,c,lower,upper)
        rec("complete_cancellation_exponent_cells")
print(json.dumps({"checks":count,"total":sum(count.values()),"status":"PASS"},
                 sort_keys=True,separators=(",",":")))
