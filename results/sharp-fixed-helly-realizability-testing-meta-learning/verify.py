#!/usr/bin/env python3
"""Exact finite controls: no external packages, numerical tolerance or random seed."""
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
from fractions import Fraction as Q
import json

C=Counter()

def test(tag, cond):
    assert cond, tag
    C[tag]+=1

def bits(x,m):
    return tuple((x>>i)&1 for i in range(m))
def parity(b):
    return sum(b)%2
def dest(i,b,m,flip):
    b=b^int(i==0 and flip)
    return i if b==0 else (i+1 if i<m-1 else m-2)
def full(b,m,flip=0):
    return len({dest(i,z,m,flip) for i,z in enumerate(b)})==m

# Literal full images and every observed coordinate restriction.
for m in range(2,10):
    bank=list(product(range(2),repeat=m))
    for flip in range(2):
        for b in bank:
            a=list(b); a[0]^=flip
            test('physical_full_images',full(b,m,flip)==(tuple(a)==(0,)*m or tuple(a)==(0,)*(m-2)+(1,1)))
        for tau in range(2):
            B=[b for b in bank if parity(b)==(1^tau)]
            test('realizable_parity_bank',sum(full(b,m,tau) for b in B)==0)
            test('wrong_rep_full_count',sum(full(b,m,1^tau) for b in B)==2)
    for mask in range(1<<m):
        obs=[i for i in range(m) if mask>>i&1]
        tables=[Counter(tuple(b[i] for i in obs) for b in bank if parity(b)==v) for v in range(2)]
        if len(obs)<m:
            test('strict_projection_identical',tables[0]==tables[1])
            for x in product(range(2),repeat=len(obs)):
                test('strict_projection_uniform',tables[0][x]==2**(m-1-len(obs)))
        else:
            test('full_projection_disjoint',not (tables[0].keys()&tables[1].keys()))

# Explicit class words, all partial labeled samples, and minimal-witness criterion.
def cosingletons(m,d):
    return [tuple(1-int(i==neg[j]) for j in range(d) for i in range(m))+(1,) for neg in product(range(m),repeat=d)]
def enc_consistent(words,S):
    return any(all(s==2 or s==w[i] for i,s in enumerate(S)) for w in words)
def formula_consistent(m,d,S):
    return S[-1]!=0 and all(S[j*m:(j+1)*m].count(0)<=1 and S[j*m:(j+1)*m].count(1)<m for j in range(d))
for m,d in [(2,1),(2,2),(2,3),(3,1),(3,2),(4,1),(4,2),(5,1),(6,1),(7,1)]:
    F=cosingletons(m,d); k=m*d+1
    V=0
    for mask in range(1<<k):
        I=[j for j in range(k) if mask>>j&1]
        is_shattered=len({tuple(f[i] for i in I) for f in F})==2**len(I)
        test('physical_vc_supports',is_shattered==(k-1 not in I and all(sum(j*m<=i<(j+1)*m for i in I)<=1 for j in range(d))))
        if is_shattered: V=max(V,len(I))
    test('physical_vc_dimension',V==d)
    for S in product(range(3),repeat=k):
        actual=enc_consistent(F,S); test('physical_sample_consistency',actual==formula_consistent(m,d,S))
        if not actual:
            chosen=[i for i,s in enumerate(S) if s!=2]
            # Greedy delete single coordinates while infeasibility survives.
            T=list(S)
            for i in chosen:
                v=T[i]; T[i]=2
                if enc_consistent(F,T): T[i]=v
            test('literal_minimal_certificate',sum(s!=2 for s in T)<=m and not enc_consistent(F,T))
    T=[2]*k
    for i in range(m): T[i]=1
    test('exact_helly_lower',not enc_consistent(F,T))
    for i in range(m):
        U=T[:];U[i]=2
        test('exact_helly_lower',enc_consistent(F,U))

# Exact weighted physical occupancy distribution and independent inclusion-exclusion.
for m in range(2,6):
    for d in range(1,4):
        k=m*d; D=2*k+3; dummy=D-k
        by={0:1}; block=[((1<<m)-1)<<(m*j) for j in range(d)]
        for n in range(0,2*m+2):
            total=sum(by.values()); actual=sum(z for mask,z in by.items() if any(mask&B==B for B in block))
            other=sum((-1)**(j+1)*comb(d,j)*sum((-1)**i*comb(j*m,i)*(D-i)**n for i in range(j*m+1)) for j in range(1,d+1))
            test('occupancy_total',total==D**n)
            test('physical_disclosure_count',actual==other)
            test('disclosure_union_bound',actual<=d*n**m*D**max(0,n-m) if n>=m else actual==0)
            test('co_singleton_sample_error',Q(d,D)==min(sum(Q(1,D) for i,x in enumerate(f[:-1]) if x==0) for f in cosingletons(m,d)))
            if n>0:
                test('literal_index_disclosure_monotone',Q(actual,total)>=prev)
            prev=Q(actual,total)
            if n==2*m+1: break
            nxt=defaultdict(int)
            for mask,z in by.items():
                nxt[mask]+=dummy*z
                for i in range(k): nxt[mask|(1<<i)]+=z
            by=nxt

# Full ordered physical tapes, not just projected masks. Under the two hidden
# parities, the common likelihood is identical exactly on no complete block.
def taskrows(m,d,n,tau):
    k=m*d
    vectors=[b for b in product(range(2),repeat=m) if parity(b)==1^tau]
    count=defaultdict(int)
    # physical ids: 0=dummy, 1+2*coordinate+version
    for banks in product(vectors,repeat=d):
        vals=[0]+[1+2*(j*m+i)+banks[j][i] for j in range(d) for i in range(m)]
        for tape in product(range(k+1),repeat=n):
            out=tuple(vals[i] for i in tape)
            count[out]+= (k+3)**tape.count(0)
    return count,len(vectors)**d*(2*k+3)**n
def revealed(m,d,tape):
    idx={(u-1)//2 for u in tape if u}
    for j in range(d):
        if all(j*m+i in idx for i in range(m)):
            return True
    return False
for m,d in [(2,1),(2,2),(2,3),(3,1),(3,2),(4,1),(5,1)]:
    for n in range(1,min(5,m+2)):
        a,N=taskrows(m,d,n,0)
        b,M=taskrows(m,d,n,1)
        test('physical_task_mass',N==M==sum(a.values())==sum(b.values()))
        common=0; disclose=0
        for tape in a.keys()|b.keys():
            if revealed(m,d,tape):
                test('full_tape_disjoint_likelihood',not (a[tape] and b[tape]))
                disclose+=a[tape]
            else:
                test('hidden_tape_equal_likelihood',a[tape]==b[tape]>0);common+=a[tape]
        test('physical_tv_equals_disclosure',common+disclose==N)

# Exact joint meta posterior for two group bits and two tasks (actual observations).
m=d=1 # replaced below; keep finite physical model
m=2; d=1; v=2; n=2
rows=[taskrows(m,d,n,tau)[0] for tau in range(2)]
keys=sorted(rows[0].keys()|rows[1].keys())
for groups in product(range(v),repeat=2):
    for tapes in product(keys,repeat=2):
        weights={tau:rows[tau[groups[0]]].get(tapes[0],0)*rows[tau[groups[1]]].get(tapes[1],0) for tau in product(range(2),repeat=v)}
        Z=sum(weights.values())
        if not Z: continue
        exposed={g for g,tape in zip(groups,tapes) if revealed(m,d,tape)}
        live=[tau for tau,z in weights.items() if z]
        test('posterior_uniform_unknown_bits',len(live)==2**(v-len(exposed)) and len({weights[tau] for tau in live})==1)
        for g in range(v):
            test('posterior_exact_bit_marginal',len({tau[g] for tau in live})==(1 if g in exposed else 2))
        for guess in product(range(2),repeat=v):
            loss=sum(weights[tau]*sum(t!=p for t,p in zip(tau,guess)) for tau in live)
            test('posterior_expected_hamming',2*loss>=(v-len(exposed))*Z)

# Disjoint-witness inclusion-exclusion, pair covariance, second moment and hit probability.
def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0
for N in range(2,43):
    for m in range(2,min(N,7)+1):
        for n in range(m,N+1):
            denom=comb(N,n)
            pi=Q(choose(N-m,n-m),denom)
            joint=Q(choose(N-2*m,n-2*m),denom)
            test('disjoint_negative_covariance',joint<=pi*pi)
            test('falling_factor_lower',pi>=Q(n,m*N)**m)
            for J in range(1,N//m+1):
                hit=Q(sum((-1)**(i+1)*comb(J,i)*choose(N-i*m,n-i*m) for i in range(1,J+1)),denom)
                mean=J*pi
                test('actual_witness_union_hit',0<=hit<=1 and hit>=mean/(1+mean))
                test('second_moment',J*pi+J*(J-1)*joint<=mean+mean*mean)

# Actual small Bernoulli selections and their uniform extensions.
for N in range(2,9):
    for n in range(1,N+1):
        p=Q(n,2*N)
        ext=defaultdict(Q)
        miss=Q(0); oversize=Q(0)
        for mask in range(1<<N):
            B=frozenset(i for i in range(N) if mask>>i&1)
            w=p**len(B)*(1-p)**(N-len(B))
            if len(B)<=n:
                L=[B|frozenset(t) for t in combinations(set(range(N))-B,n-len(B))]
            else:
                oversize+=w
                L=list(map(frozenset,combinations(B,n)))
            for t in L: ext[t]+=w/len(L)
        for t,z in ext.items(): test('uniform_padded_subsample',z==Q(1,comb(N,n)))
        for m in range(1,min(n,N)+1):
            J=N//m
            witnesses=[frozenset(range(j*m,(j+1)*m)) for j in range(J)]
            miss=sum(z for t,z in ext.items() if not any(w<=t for w in witnesses))
            test('physical_bernoulli_miss_bound',miss<=(1-p**m)**J+oversize)

print(json.dumps({'counts':dict(sorted(C.items())),'total':sum(C.values()),'status':'PASS'},sort_keys=True,indent=2))
