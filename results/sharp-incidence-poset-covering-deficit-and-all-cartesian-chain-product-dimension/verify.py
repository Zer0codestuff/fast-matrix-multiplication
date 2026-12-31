#!/usr/bin/env python3
"""Exact finite order-witness controls; no layout or numerical algorithm."""
from itertools import product,combinations,permutations
from collections import Counter
import json, math

counts=Counter()
def ck(key,ok):
    if not ok: raise AssertionError(key)
    counts[key]+=1

def universe(blocks,free=0):
    n=sum(blocks)+free; allmask=(1<<n)-1; masks=[]; start=0
    for k in blocks:
        masks.append(((1<<k)-1)<<start); start+=k
    U=[a for a in range(1<<n) if all(0<a&b<b for b in masks)]
    return n,allmask,U,masks

def maximal_families(blocks,free=0):
    n,M,U,masks=universe(blocks,free)
    ck("complement_closed_universe",all(M^a in U for a in U))
    pairs=[(a,M^a) for a in U if a<(M^a)]
    families=[]
    for bits in product((0,1),repeat=len(pairs)):
        A=tuple(pairs[j][bit] for j,bit in enumerate(bits))
        if not all(a&b for a in A for b in A): continue
        ck("maximal_complement_family",all(any(not (z&a) for a in A) for z in U if z not in A))
        families.append(A)
    return n,U,masks,families

def order_from_families(n,F):
    orders=[]
    for i in range(n):
        order=sorted(range(len(F)),key=lambda x:tuple((v>>i)&1 for v in F[x]))
        ck("strict_row_word",len({tuple((v>>i)&1 for v in a) for a in F})==len(F))
        orders.append({x:j for j,x in enumerate(order)})
    for x,y in permutations(range(len(F)),2):
        a=sum(1<<i for i in range(n) if orders[i][x]>orders[i][y])
        k=next(j for j in range(len(F[x])) if F[x][j]!=F[y][j])
        ck("literal_first_complement_comparison",a==F[x][k])
    for x,y,z in permutations(range(len(F)),3):
        ck("actual_three_suitable",any(o[x]>o[y] and o[x]>o[z] for o in orders))
    return orders

def R(m):return [frozenset([x]) for x in range(m)]+[frozenset([x,y]) for x,y in combinations(range(m),2)]
def check_cover(RR,f,gamma,r):
    for X in RR:
        cx=[gamma[i](v) for i,v in enumerate(f[X])]
        ck("actual_reflexive_color_coverage",set(cx)==set(range(r)))
        for Y in RR:
            a,b=f[X],f[Y]
            ck("physical_order_witness",all(v<=w for v,w in zip(a,b))==(X<=Y))
            if X<=Y:
                common={gamma[i](v) for i,(v,w) in enumerate(zip(a,b)) if v==w}
                ck("actual_comparable_all_colors",common==set(range(r)))

def repeat_sets(m,f,gamma,r):
    Ds={}; c=len(next(iter(f.values())))-r
    for x in range(m):
        a=f[frozenset([x])]
        b=[gamma[i](v) for i,v in enumerate(a)]
        cnt=Counter(b)
        D={i for i,z in enumerate(b) if cnt[z]>=2}; Ds[x]=D
        ck("literal_repeated_color_deficit",sum(v-1 for v in cnt.values())==c and len(D)<=2*c)
        for y in range(m):
            if x==y: continue
            bb=f[frozenset([y])]
            for i,(v,w) in enumerate(zip(a,bb)):
                ck("increasing_row_must_repeat",v>=w or i in D)
    return Ds

for blocks,free in [((2,),0),((3,),0),((4,),0),((2,2),0),((2,3),0),((),3),((2,),2)]:
    n,U,masks,F=maximal_families(blocks,free)
    ck("family_upper",len(F)<=2**(len(U)//2))
    if n>=2:
        layers={k:[a for a in U if a.bit_count()==k] for k in range(1,n//2+1)}
        layer=max(layers.values(),key=len)
        if layer:
            i=max(range(n),key=lambda j:sum((a>>j)&1 for a in layer))
            bank=[a for a in layer if (a>>i)&1]
            ck("largest_layer_choice_lower",len(bank)*n*(n+1)>=len(U))
            M=(1<<n)-1
            for bits in product((0,1),repeat=len(bank)):
                A=[a if b else M^a for a,b in zip(bank,bits)]
                ck("all_actual_partial_complement_choices_intersect",all(a&b for a in A for b in A))
            ck("actual_family_lower",len(F)>=2**len(bank))
    W=F[:min(14,len(F))]
    orders=order_from_families(n,W)
    if not free and len(W)>=3:
        m=len(W); RR=R(m); colors=[j for j,k in enumerate(blocks) for _ in range(k)]
        for extra in range(3):
            r=len(blocks)+extra
            f={X:tuple(max(o[x] for x in X) for o in orders)+(0,)*extra for X in RR}
            gamma=[lambda v,j=j:j for j in colors+list(range(len(blocks),r))]
            check_cover(RR,f,gamma,r)
            repeat_sets(m,f,gamma,r)

# Literal finite weak-coordinate orders, with arbitrary ties. Test every
# 3/4-vertex 2-row weak order pair and every 3-vertex 3-row combination.
for m,k,alphabet in [(3,2,3),(4,2,2),(3,3,3)]:
    for tape in product(range(alphabet),repeat=m*k):
        V=[tape[i*m:(i+1)*m] for i in range(k)]
        if any(all(v[x]<v[y] for v in V) or all(v[x]>v[y] for v in V)
               for x,y in combinations(range(m),2)):continue
        sigma=[sum(v[x] for v in V) for x in range(m)]
        O=[]
        for i,v in enumerate(V):
            O.append({x:j for j,x in enumerate(sorted(range(m),key=lambda x:(v[x],-sigma[x],-x if i==1 else x)))})
        for x,y in combinations(range(m),2):
            signs={o[x]<o[y] for o in O}
            ck("literal_tie_refinement_both_orientations",signs=={False,True})
            for v,o in zip(V,O):
                ck("literal_tie_refinement_preserves_strict",v[x]==v[y] or (v[x]<v[y])==(o[x]<o[y]))

# Physical covering with vertex-dependent chain-element colors and a
# nontrivial sunflower of actual repeated-color row sets (different petals).
for m in range(3,13):
    RR=R(m); r=m+1
    f={X:tuple(int(i in X) for i in range(m))+(0,)*(m+1) for X in RR}
    gamma=[lambda v,i=i: i+1 if v else 0 for i in range(m)]+[lambda v,j=j:j for j in range(r)]
    check_cover(RR,f,gamma,r)
    Ds=repeat_sets(m,f,gamma,r); K=set.intersection(*Ds.values())
    for y,z in combinations(range(m),2):
        ck("actual_repeat_set_sunflower",Ds[y]&Ds[z]==K)
    for x,y,z in permutations(range(m),3):
        a,b,c=(f[frozenset([v])] for v in (x,y,z))
        ck("actual_core_three_witness",any(a[i]>max(b[i],c[i]) for i in K))
    for x,D in Ds.items():
        a=f[frozenset([x])]; col=[gamma[j](v) for j,v in enumerate(a)]
        groups=[{i for i in D if col[i]==j} for j in set(col[i] for i in D)]
        full=[J for J in groups if J<=K]; extra=K-set.union(set(),*full)
        volume=(2**len(extra))*math.prod(2**len(J)-2 for J in full)
        excess=sum(len(J)-1 for J in groups)
        ck("actual_sunflower_excess_ledger",excess==m)
        ck("exact_sunflower_volume_squared",volume**2<=6**excess)

# Exact integer products for balanced fixed q and variable q optimum.
# The recurrence enumerates all possible positive part sizes without floats.
maxc=35
dp={(0,0):1}
for q in range(1,maxc+1):
    for c in range(q,maxc+1):
        dp[q,c]=max((dp[q-1,c-u]*(2**(u+1)-2)
                     for u in range(1,c-q+2) if (q-1,c-u) in dp),default=0)
        a,b=divmod(c,q); balanced=(2**(a+1)-2)**(q-b)*(2**(a+2)-2)**b
        ck("balanced_integer_part_optimum",balanced==dp[q,c])
for k in range(2,120):
    ck("exact_per_block_volume_squared",max(2**k-2,2**(k-1))**2<=6**(k-1))
for r in range(1,36):
    old=1
    for c in range(1,36):
        opt=max(dp[q,c] for q in range(1,min(r,c)+1))
        ck("at_least_unit_log_increment",opt>=2*old); old=opt
        ck("unlimited_capacity_upper_squared",opt**2<=6**c)
        if r>= (c+1)//2:
            ck("unlimited_twos_lower",opt>=6**(c//2)*2**(c%2))
print(json.dumps({"checks":dict(sorted(counts.items())),"total":sum(counts.values()),
                  "scope":"literal exact finite order witnesses only"},sort_keys=True,indent=2))
