#!/usr/bin/env python3
"""Finite exact controls of abstract comparison patterns; not a sorting benchmark."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, combinations, product
from random import Random
import json
from math import comb

rng = Random(26012301127)
checks = Counter()

def check(c, name):
    assert c, name
    checks[name] += 1

def rankmap(values):
    order=sorted(range(len(values)),key=values.__getitem__)
    ranks=[0]*len(values)
    for r,i in enumerate(order): ranks[i]=r
    return ranks

def inv(r): return sum(r[i]>r[j] for i in range(len(r)) for j in range(i+1,len(r)))
def edgeset(es): return {tuple(sorted((i,j))) for i,j in es if i!=j}

def closure(ranks, edges):
    n=len(ranks); out=[0]*n
    for i,j in edges:
        if ranks[i]>ranks[j]: i,j=j,i
        out[i]|=1<<j
    for u in sorted(range(n),key=lambda i:-ranks[i]):
        x=out[u]
        while x:
            v=(x&-x).bit_length()-1
            x &= x-1
            out[u]|=out[v]
    return out

def known(cl,i,j): return i==j or bool((cl[i]>>j)&1 or (cl[j]>>i)&1)

def banks(n,s,shift):
    blocks={}
    for i in range(n): blocks.setdefault((i+shift)//s,[]).append(i)
    return blocks

def route_edges(n,L):
    edges=edgeset((i,j) for i in range(n) for j in range(i+1,min(n,i+4)))
    bank={}
    s=1
    while s<=n:
        shift=rng.randrange(s); b=banks(n,s,shift)
        piv={k:rng.choice(v) for k,v in b.items()}
        bank[s]=(shift,piv)
        for k,ls in b.items():
            for i in ls:
                for q in (k-1,k+1):
                    if q in piv: edges.add(tuple(sorted((i,piv[q]))))
        s*=L
    return edges,bank

def designated(i,j,L,bank):
    if j-i<=3: return [i,j]
    s=1
    while 4*s*L<=j-i: s*=L
    shift,piv=bank[s]
    a,b=(i+shift)//s,(j+shift)//s
    return [i]+[piv[k] for k in range(a+1,b)]+[j]

# Exact physical rank tails for all permutations through 7 plus deterministic larger controls.
def check_rank(r):
    n=len(r); K=inv(r); D=[abs(i-r[i]) for i in range(n)]
    checks['permutations']+=1
    check(sum(D)<=2*K,'footrule')
    trueD=[0]*n
    for i,p in enumerate(r): trueD[p]=D[i]
    pairs=[]
    for p in range(n):
        for q in range(p+1,n):
            vs=sorted(trueD[p:q+1]); md=vs[(len(vs)-1)//2]
            R=max(md,trueD[p],trueD[q]); g=q-p
            check(2*sum(v<=R for v in vs)>=len(vs),'median_half')
            pairs.append((R,g))
            # actual containing dyadic bank includes endpoints and all low displacement ranks
            ids=[i for i in range(n) if p<=r[i]<=q and D[i]<=R]
            ids.extend([r.index(p),r.index(q)])
            lo,hi=min(ids),max(ids); w=hi-lo+1; ell=1
            while ell<w: ell*=2
            b0=(lo//ell)*ell; b1=min(n,b0+2*ell)
            check(b0<=lo<=hi<b1 and b1-b0<=4*w,'actual_span_cover')
    for x in (Fraction(1),Fraction(3,2),Fraction(2),Fraction(4),Fraction(8)):
        bad=sum(Fraction(R,g)>x for R,g in pairs)
        check(bad*x<=4*sum(D),'displacement_tail')

for n in range(2,8):
    for r in permutations(range(n)): check_rank(list(r))
for n in (8,13,22,35,48):
    for t in range(28):
        r=list(range(n)); rng.shuffle(r)
        check_rank(r)

# First round route path: literal queried edges, true directions, and actual final closure.
for n in (5,8,11,17,29,44,63):
    for L in (2,3,5,8):
        for t in range(36):
            r=list(range(n))
            # hard near-sorted and random order patterns
            if t%3==0: rng.shuffle(r)
            else:
                for _ in range(t%11):
                    i=rng.randrange(n); j=min(n-1,i+rng.randrange(1,1+n//3)); r[i],r[j]=r[j],r[i]
            E,bank=route_edges(n,L); cl=closure(r,E)
            checks['route_instances']+=1
            for i in range(n):
                for j in range(i+1,n):
                    path=designated(i,j,L,bank)
                    check(all(a<b for a,b in zip(path,path[1:])),'path_predicted_order')
                    check(all((a,b) in E for a,b in zip(path,path[1:])),'path_actual_edges')
                    clean=all(r[a]<r[b] for a,b in zip(path,path[1:]))
                    if clean: check(known(cl,i,j),'path_actual_closure')
                    if not known(cl,i,j) and r[i]<r[j]: check(not clean,'unresolved_path_inversion')
            E2=E|{(i,j) for i in range(n) for j in range(i+1,n) if not known(cl,i,j)}
            K2=closure(r,E2)
            check(all(known(K2,i,j) for i in range(n) for j in range(i+1,n)),'route_final_complete')

# Crossing windows and count of designated endpoint/internal routes independent of pivot choices.
for n in (7,11,17,25,40):
    for L in (2,3,5,8):
        scales=[]; s=1
        while s<=n: scales.append(s); s*=L
        for x in range(n):
            for y in range(x+1,n):
                delta=y-x; acc=Fraction(0)
                for s in scales:
                    good=sum((y+h)//s==(x+h)//s+1 for h in range(s))
                    p=Fraction(good,s); acc+=p
                    check(p<= (min(Fraction(1),Fraction(delta,s)) if delta<2*s else 0),'shift_crossing_exact')
                check(acc<=3,'crossing_geometric_sum')
        # Count every pair at its designated scale for every shift and all possible edge roles.
        for s in scales:
            for shift in range(s):
                b=banks(n,s,shift)
                ends=Counter(); internal=Counter()
                for i in range(n):
                    for j in range(i+4*s,min(n,i+4*L*s)):
                        a,z=(i+shift)//s,(j+shift)//s
                        check(z-a>=3,'interior_blocks_exist')
                        check(all(len(b[k])==s for k in range(a+1,z)),'interior_blocks_full')
                        for y in b[a+1]: ends[(i,y,0)]+=1
                        for x in b[z-1]: ends[(x,j,1)]+=1
                        for k in range(a+1,z-1):
                            for x in b[k]:
                                for y in b[k+1]: internal[(x,y)]+=1
                for c in ends.values(): check(c<=4*L*s,'endpoint_charge_count')
                for c in internal.values(): check(c<=(4*L*s)**2,'internal_charge_count')

# Exact hard rotations, actual rank displacement, mandatory first-step obstruction.
for n in (24,35,49,72):
    for a in range(1,5):
        for L in (4,5):
            b=L*a
            if b>n//4: continue
            for cap in (max(a,n//3),n):
                K=cap
                for shift in range(3*a):
                    bl=banks(n,3*a,shift)
                    full=[ls for ls in bl.values() if len(ls)==3*a]
                    t=min(K//a,len(full))
                    if not t: continue
                    for _ in range(4):
                        chosen=rng.sample(full,t); outliers=[]; r=list(range(n))
                        for ls in chosen:
                            i=rng.choice(ls[:a]); outliers.append(i)
                            r[i]=i+a
                            for j in range(i+1,i+a+1): r[j]=j-1
                        check(len(set(r))==n and inv(r)==t*a<=K,'rotation_budget')
                        check(all(r[i]==i+a for i in outliers),'rotation_exact_rank')
                        E=edgeset((rng.randrange(n),rng.randrange(n)) for _ in range(3*n)); cl=closure(r,E)
                        for i in outliers:
                            if not(n//4<=i<3*n//4 and i+b<n): continue
                            if any((i,j) in E for j in range(i+a,i+b+1)): continue
                            for j in range(n):
                                if i+a<r[j]<i+b:
                                    check(not known(cl,i,j),'rotation_mandatory_pair')
                for i in range(n//4,3*n//4):
                    p=Fraction(0)
                    for shift in range(3*a):
                        full=[ls for ls in banks(n,3*a,shift).values() if len(ls)==3*a]
                        t=min(K//a,len(full))
                        if any(i in ls[:a] for ls in full): p+=Fraction(t,3*a*a*len(full))
                    if a<=K//4 and 3*a<=n//4: check(p>=Fraction(K,20*n*a),'rotation_source_probability')

# Exact local shift-gap average and convexity for all tested offset masks through length 12.
for a in range(1,13):
    for mask in range(1<<a):
        offsets=[a+1+j for j in range(a) if (mask>>j)&1]
        total=0
        for tau in range(a,2*a):
            nxt=min([z for z in offsets if z>tau]+[2*a+1]); total+=nxt-tau-1
        d=len(offsets); avg=Fraction(total,a)
        check(avg>=Fraction(a,2*(d+1))-Fraction(1,2),'gap_average_exact')
        if a>=4*(d+1): check(avg>=Fraction(a,4*(d+1)),'gap_average_positive')

# Actual overlapping sparse outlier order patterns: compare only ranks, not key implementation.
for n in (21,34,55):
    for a in (2,3,5,7):
        if n<4*a: continue
        for t in (1,2,4,7):
            for _ in range(50):
                moved=set(rng.sample(range(n),t)); tau={i:rng.randrange(a,2*a) for i in moved}
                v=[i*(n+1) if i not in moved else (i+tau[i])*(n+1)+i+1 for i in range(n)]
                r=rankmap(v); check(len(set(v))==n and inv(r)<=2*a*t,'sparse_outlier_budget')
                E=edgeset((rng.randrange(n),rng.randrange(n)) for _ in range(2*n)); cl=closure(r,E)
                for i in moved:
                    if i>=n//2 or i+2*a>=n: continue
                    neighbors={y if x==i else x for x,y in E if x==i or y==i}
                    if neighbors&moved: continue
                    nxt=min([j for j in neighbors if j>i+tau[i]]+[i+2*a+1])
                    for j in range(i+tau[i]+1,min(n,nxt)):
                        if j not in moved:
                            check(r[i]<r[j] and not known(cl,i,j),'sparse_mandatory_pair')

# Actual pivot interval refinement: each pivot determines all within-interval between relations,
# even when previously-known comparisons are skipped; final remaining pairs are exact.
def overlap_intervals(n):
    e=1; ls=[]
    while True:
        for t in range(-1,(n+e-1)//e):
            l=max(0,t*e); h=min(n,(t+2)*e)
            if l<h: ls.append((e,tuple(range(l,h))))
        if e>=n: break
        e*=2
    return ls
for n in (7,13,22,35):
    I=overlap_intervals(n)
    for e in set(e for e,_ in I):
        for i in range(n): check(sum(i in b for f,b in I if f==e)<=2,'two_interval_memberships')
    for _ in range(48):
        r=list(range(n)); rng.shuffle(r); E,_=route_edges(n,2)
        for t,m in enumerate((2,4,8)):
            before=closure(r,E); new=set(); samples=[]
            for _,b in I:
                piv=list(b) if m>=len(b) else [rng.choice(b) for _ in range(m)]
                samples.append((b,piv))
                for u in piv:
                    for v in b:
                        if not known(before,u,v): new.add(tuple(sorted((u,v))))
            E|=new; after=closure(r,E)
            for b,piv in samples:
                for u,v in combinations(b,2):
                    if any(min(r[u],r[v])<=r[p]<=max(r[u],r[v]) for p in piv):
                        check(known(after,u,v),'pivot_actual_between_recovery')
        before=closure(r,E)
        E|={(i,j) for i in range(n) for j in range(i+1,n) if not known(before,i,j)}
        final=closure(r,E)
        check(all(known(final,i,j) for i in range(n) for j in range(i+1,n)),'all_round_final_complete')

# Exact pair gap proxy and cost guard for all small interval lengths and sample counts.
for ell in range(2,90):
    for m in range(1,ell):
        s=sum(Fraction(ell-j+1)*Fraction(ell-j,ell)**m for j in range(2,ell+1))
        check(s*m<=ell*ell,'pivot_pair_proxy')

# ALL-BUDGET SUCCESSOR CONTROLS (previous tests above retained literally).

# Fixed-shift sparse outliers: intermediate-budget window witnesses, including
# overlapping shifts (unlike the low-budget disjoint rotations).
for n in (30,53,79):
    for a in (2,3,5,7):
        for L in (4,5):
            b=L*a
            if b>n//2: continue
            for t in (2,5,9):
                for _ in range(24):
                    moved=set(rng.sample(range(n),t))
                    v=[(i+a)*(n+1)+i+1 if i in moved else i*(n+1) for i in range(n)]
                    r=rankmap(v); check(len(set(v))==n and inv(r)<=a*t,'intermediate_fixed_shift_budget')
                    E=edgeset((rng.randrange(n),rng.randrange(n)) for _ in range(n*2)); cl=closure(r,E)
                    for i in moved:
                        if i>=n//2 or i+b>=n: continue
                        neighbors={y if x==i else x for x,y in E if x==i or y==i}
                        if neighbors&moved or any(i+a+1<=j<=i+b for j in neighbors): continue
                        for j in range(i+a+1,i+b+1):
                            if j not in moved:
                                check(r[i]<r[j] and not known(cl,i,j),'intermediate_literal_pairs')

# Ceiling-obstacle geometry for arbitrary compared-outlier cases. The integer
# addresses here are mathematical fixtures for the hidden order, not key access.
# Formula matches the proof with 0-based fixture indices and positive fractions.
for n in (24,41,68):
    for a in (3,5,8):
        for t in (2,4,8,12):
            for _ in range(80):
                moved=set(rng.sample(range(n),t)); tau={i:rng.randrange(a,2*a) for i in moved}
                v=[i*(n+1) if i not in moved else (i+tau[i])*(n+1)+i+1 for i in range(n)]
                r=rankmap(v)
                E=edgeset((rng.randrange(n),rng.randrange(n)) for _ in range(3*n)); cl=closure(r,E)
                for i in moved:
                    if i>=n//2 or i+2*a>=n: continue
                    neighbors={y if x==i else x for x,y in E if x==i or y==i}
                    tested={j for j in neighbors if i+a+1<=j<=i+2*a}
                    xe=neighbors&moved
                    obstacles=tested|{(v[j]+n)//(n+1) for j in xe if i+a+1<=(v[j]+n)//(n+1)<=i+2*a}
                    check(len(obstacles)<=len(tested)+len(xe),'ceiling_obstacle_count')
                    nxt=min([j for j in obstacles if j>i+tau[i]]+[i+2*a+1])
                    addresses=list(range(i+tau[i]+1,nxt))
                    for j in addresses:
                        check(j not in neighbors,'ceiling_address_untested')
                        if j not in moved:
                            check(r[i]<r[j] and not known(cl,i,j),'ceiling_actual_mandatory_pair')
                            check(not any(v[i]<v[z]<=v[j] for z in neighbors),'ceiling_no_outgoing_step')
                            if xe: checks['ceiling_with_compared_outliers']+=1
                    # Vary just this source shift, holding the exact neighbor reveal fixed.
                    su=sum(min([j for j in obstacles if j>i+z]+[i+2*a+1])-(i+z)-1 for z in range(a,2*a))
                    check(Fraction(su,a)>=Fraction(a,2*(len(obstacles)+1))-Fraction(1,2),'ceiling_gap_mean')
                    if a>=4*(len(tested)+len(xe)+1):
                        check(Fraction(su,a)>=Fraction(a,4*(len(tested)+len(xe)+1)),'ceiling_gap_positive')

# Explicit same-integer-bin compared moved keys: a larger fractional offset
# must block the next integer, which is why the proof uses the ceiling.
for n in (20,31):
    for a in (3,5):
        for i in range(n//4):
            for z in range(a+1,2*a):
                j=i+1
                v=[k*(n+1) for k in range(n)]
                v[i]=(i+z)*(n+1)+i+1
                v[j]=(j+z-1)*(n+1)+j+1
                check(v[i]//(n+1)==v[j]//(n+1) and v[i]<v[j],'same_bin_larger_compared')
                check((v[j]+n)//(n+1)==i+z+1,'same_bin_ceiling_blocks_next_integer')

# Exact selection-without-replacement reveal census independent of key shifts.
for n in range(5,12):
    i=0
    for deg in range(1,n-1):
        neighbors=set(range(1,deg+1)); others=set(range(deg+1,n))
        if not others: continue
        for t in range(1,min(5,n)):
            counts=Counter(); hit=Counter(); xx=Fraction(0); reciprocal=Fraction(0)
            den=comb(n-1,t-1)
            for remaining in combinations(range(1,n),t-1):
                S=set(remaining); revealed=tuple(sorted(S&neighbors)); X=len(revealed)
                counts[revealed]+=1; xx+=Fraction(X,den); reciprocal+=Fraction(1,den*(1+deg+X))
                for j in S&others: hit[(revealed,j)]+=1
            check(xx==Fraction(deg*(t-1),n-1),'compared_outlier_expectation_exact')
            check(reciprocal>=1/(1+deg+xx),'obstacle_reciprocal_jensen')
            for reveal,c in counts.items():
                for j in others:
                    check(Fraction(hit[(reveal,j)],c)==Fraction(t-1-len(reveal),len(others)),'conditional_unqueried_uniform')

# Disjoint scale-window degree ledger (pure combinatorial query counts).
for n in (33,61,97):
    E=edgeset((rng.randrange(n),rng.randrange(n)) for _ in range(4*n))
    for L in (4,6,9):
        scales=[]; a=1
        while 2*a<=n:
            scales.append((a+1,L*a)); a*=L+2
        contributions=sum(sum(l<=j-i<=h for l,h in scales) for i,j in E)
        check(contributions<=len(E),'intermediate_window_disjoint_ledger')
    scales=[]; a=1
    while 2*a<=n:
        scales.append((a+1,2*a)); a*=4
    check(sum(sum(l<=j-i<=h for l,h in scales) for i,j in E)<=len(E),'high_window_disjoint_ledger')

# Truncated scale cover: actual true-rank median spans, at every selected B.
for n in (8,13,22,35,56):
    for _ in range(36):
        r=list(range(n)); rng.shuffle(r); D=[abs(i-r[i]) for i in range(n)]; ids=sorted(range(n),key=lambda i:r[i]); trueD=[D[i] for i in ids]
        for B in (1,2,5,max(1,n//3),max(1,n//2)):
            bank=[(e,b) for e,b in overlap_intervals(n) if e>=B]
            for p in range(n):
                for q in range(p+1,n):
                    g=q-p; v=sorted(trueD[p:q+1]); R=max(trueD[p],trueD[q],v[(len(v)-1)//2]); w=g+2*R+1
                    low=max(0,p-R); high=min(n-1,q+R)
                    candidates=[b for e,b in bank if b[0]<=low and high<=b[-1]]
                    check(bool(candidates),'truncated_span_exists')
                    b=min(candidates,key=len)
                    check(len(b)<=4*max(B,w),'truncated_span_size')
                    check(2*sum(p<=r[i]<=q for i in b)>=g+1,'truncated_span_actual_hits')
                    if w<B: check(len(b)<=4*B,'truncated_small_span_size')

# Exact geometric tail for small spans, clearing denominators via Fraction.
for B in range(2,81):
    for m in range(1,81):
        s=sum(Fraction(8*B-g,8*B)**m for g in range(1,B))
        check(m*s<=8*B,'truncated_small_span_proxy')

print(json.dumps({'status':'PASS','checks':dict(sorted(checks.items())),
                  'total':sum(checks.values()),'seed':26012301127},sort_keys=True,indent=2))
