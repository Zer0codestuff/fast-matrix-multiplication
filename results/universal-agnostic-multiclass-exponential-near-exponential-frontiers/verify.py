#!/usr/bin/env python3
from collections import Counter
from fractions import Fraction as F
from itertools import product,combinations
from math import comb
import json

C=Counter()
def check(ok,key):
    assert ok,key
    C[key]+=1

# Actual eluder label banks, including distinct private labels in earlier rows.
for m in range(2,15):
    a=[100+i for i in range(1,m+1)]
    H=[[a[j-1] if j<i else i for j in range(1,m+1)] for i in range(1,m+1)]
    P=[None]
    for j in range(1,m+1):
        js={H[i-1][j-1] for i in range(1,j+1)}-{a[j-1]}
        P.append({a[j-1]:F(3,4),**{y:F(1,4*len(js)) for y in js}})
        check(sum(P[j].values())==1,'actual_conditional_mass')
        check(H[j-1][j-1]!=a[j-1],'actual_eluder_diagonal')
        check(all(H[i-1][j-1]==a[j-1] for i in range(j+1,m+1)),'actual_eluder_later_agreement')
        for i in range(1,j+1):
            check(P[j][H[i-1][j-1]]>=F(1,2**(j+2)),'actual_tail_label_probability')
    for i in range(1,m+1):
        Q=[None]+[P[j] if j<i else {H[i-1][j-1]:F(1)} for j in range(1,m+1)]
        check(all(H[i-1][j-1] in Q[j] and Q[j][H[i-1][j-1]]==max(Q[j].values()) for j in range(1,m+1)),'actual_alternative_bayes')
        c=F(i+3,2**(i-1))
        check(sum(F(j+2,2**j) for j in range(i,m+1))+F(m+4,2**m)==c,'exact_infinite_tail_sum')
        # Actual tape likelihood ratios after conditioning on depth; compare all
        # small length-two tapes and all allowed labels, including shared prefix.
        for j,k in product(range(1,m+1),repeat=2):
            w=(j+2)*(j>=i)+(k+2)*(k>=i)
            for y,z in product(Q[j],Q[k]):
                r=P[j][y]*P[k][z]/(Q[j][y]*Q[k][z])
                check(r>=F(1,2**w),'actual_tape_likelihood_ratio')

# Fibers: constant-coordinate event is a pointwise lower envelope for every row.
for N in range(2,101):
    H=[(0,j,1,j,2) for j in range(3,N+3)]
    weights={(x,y):F(1,40*N) for x in range(5) for y in range(N+3)}
    constant={x:H[0][x] for x in range(5) if len({h[x] for h in H})==1}
    floor=sum(weights[x,y] for x,y in constant.items())
    check(constant=={0:0,2:1,4:2},'actual_constant_fibers')
    for h in H:
        check(sum(weights[x,h[x]] for x in range(5))>=floor,'actual_score_constant_floor')
    check(all(len({h[x] for h in H})==N for x in (1,3)),'actual_escaping_fibers')

# Bayes-mode plurality can fail without equivalence clustering.
for K in range(3,60):
    classes=[(k,) for k in range(K) for _ in range(2)]
    classes+=[(K,)]*3
    vote=Counter(h[0] for h in classes)
    check(2*K>3 and vote.most_common(1)[0][0]==K,'actual_naive_plurality_failure')

# Physical list and equivalence pair fixture. All reps share validation signature,
# but a small number differ away from validation; dominant shared copy is Bayes.
# In each list an unrelated distractor has a different signature.
D=[F(1,4),F(1,4),F(1,4),F(1,8),F(1,8)]
Q=[{0:F(1,2),1:F(1,2)}]*5
g=(0,0,1,1,0); alt=(0,0,1,0,0); bad=(0,0,1,1,2); distract=(2,2,2,2,2)
val=[0,1,2,0,2,1]
def sig(f):return tuple(f[x] for x in val)
def dist(f,h):return sum((p for p,a,b in zip(D,f,h) if a!=b),F(0))
def excess(f):return sum(p*(max(q.values())-q.get(y,0)) for p,q,y in zip(D,Q,f))
for B in (128,256,512):
    for outa,outb in [(0,0),(1,0),(0,1),(1,1),(2,0)]:
        s=3*B//4
        if outa+outb>=s:continue
        L=[[g,distract] for _ in range(s-outa-outb)] + [[alt,distract] for _ in range(outa)]+[[bad,distract] for _ in range(outb)]+[[distract] for _ in range(B-s)]
        reps=[next(f for f in li if sig(f)==sig(g)) for li in L if any(sig(f)==sig(g) for f in li)]
        check(len(reps)==s,'actual_signature_support')
        # Compute true pair-of-lists indicator; a positive distance instead of
        # unequal signature is the actual quantity in the theorem.
        badpairs=0
        # identical finite lists are grouped only to accelerate literal pair count
        cnt=Counter(tuple(li) for li in L)
        items=list(cnt)
        for ia,A in enumerate(items):
            for J in items[ia:]:
                count=comb(cnt[A],2) if A==J else cnt[A]*cnt[J]
                if any(0<dist(f,h)<=F(1,8) for f,h in product(A,J)):badpairs+=count
        if badpairs*100<=comb(B,2) and all(dist(f,h)<=F(1,8) for f,h in product(reps,repeat=2)):
            cntrep=Counter(reps); maj=max(cntrep.values())
            different=(s*s-sum(z*z for z in cntrep.values()))//2
            check(different<=badpairs,'actual_equivalence_pair_charge')
            check(2*maj>s and 75*(s-maj)<=B,'actual_dominant_equivalence')
            f=tuple(Counter(h[x] for h in reps).most_common(1)[0][0] for x in range(len(D)))
            check(f==g and excess(f)==0,'actual_exact_bayes_plurality')
# Every possible class-size partition of modest representatives; test integer
# pair counts and strict majority consequence for the accepted pair budget.
def parts(n,k=1):
    if n==0:yield ();return
    for a in range(k,n+1):
        for p in parts(n-a,a):yield (a,)+p
for B in range(4,37):
    for s in range((3*B+3)//4,B+1):
        for p in parts(s):
            ue=(s*s-sum(z*z for z in p))//2
            check(2*ue>=s*(s-max(p)),'exact_partition_pair_bound')
            if 100*ue<=comb(B,2):
                check(2*max(p)>s and 75*(s-max(p))<=B,'exact_partition_majority')
# Actual paired disagreement => plurality disagrees only when >= half reps
# differ. Explore complete small vote banks with distinct Bayes ties.
for m in range(1,9):
    for votes in product(range(3),repeat=m):
        mode=Counter(votes).most_common(1)[0][0]
        for a in range(3):
            if mode!=a:check(2*sum(v!=a for v in votes)>=m,'actual_plurality_disagreement_guard')

# Finite exact binary tests inside general multiclass noisy-path lower.
for root in range(1,20):
    d=F(1,8*root);p=(1+d)/2;q=(1-d)/2
    for N in [0,1,2,min(4*root*root,96),min(root*root,96)]:
        # Exact Binomial count law under both bit hypotheses; TV.
        a=[comb(N,k)*p**k*q**(N-k) for k in range(N+1)]
        b=[comb(N,k)*q**k*p**(N-k) for k in range(N+1)]
        check(sum(a)==sum(b)==1,'actual_binary_test_mass')
        tv=sum(abs(x-y) for x,y in zip(a,b))/2
        if N<=4*root*root:
            check(tv*tv<=F(3,32),'actual_binary_test_tv')
            check((1-tv)/2>=F(3,10),'actual_binary_test_error')
# Exact arithmetic controls for the lower-tail depth schedule and dilation.
p=F(1,4)
for i in range(2,60):
    n=(2**i)*p.denominator
    nxt=min(p/2,F(1,100*n))
    check(n*p>=1 and nxt*2<=F(1,50*n),'exact_depth_tail_schedule')
    p=nxt
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
