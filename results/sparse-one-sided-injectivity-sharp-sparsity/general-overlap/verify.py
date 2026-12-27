#!/usr/bin/env python3
"""Finite exact tests, not a replacement for the asymptotic proof."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod
import json, random

rng = random.Random(2612271345)
checks = Counter()


def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conjug(a): return (a[0],-a[1])
def sq(a): return a[0]*a[0]+a[1]*a[1]
def div(a,b):
    p=mul(a,conjug(b)); d=sq(b); return (F(p[0],d),F(p[1],d))


def actual_check(rows, i, leaves):
    # leaves indexed by actual branch column, distinct, with verified weights.
    root=rows[i]; w0=sum(sq(v) for v in root.values())
    z=(F(0),F(0)); coeff={i:(F(1),F(0))}; seen=set(root)
    expected=F(0)
    for j,L in leaves.items():
        q=len(L); assert q>0
        for l in L:
            row=rows[l]; wl=sum(sq(v) for v in row.values())
            assert l not in coeff and j in row
            assert F(sq(row[j]),wl)>=F(sq(root[j]),w0)
            assert not (set(row)-{j})&seen
            seen.update(set(row)-{j})
            coeff[l]=div((-conjug(root[j])[0],-conjug(root[j])[1]),mul((q,0),conjug(row[j])))
            expected += F(w0,q*q)
            checks['actual_relative_weight_guards']+=1
    assert set(leaves)==set(root)
    out=defaultdict(lambda:z)
    for l,x in coeff.items():
        for j,a in rows[l].items():
            out[j]=add(out[j],mul(conjug(a),x))
    for j in leaves:
        assert out[j]==z
        checks['literal_branch_cancellations']+=1
    val=sum(sq(v) for v in out.values())
    direct=sum(sq(coeff[l])*sum(sq(a) for c,a in rows[l].items() if c!=j) for j,L in leaves.items() for l in L)
    assert val==direct<=expected
    assert sum(sq(x) for x in coeff.values())>=1
    checks['literal_weighted_complex_cancellation_witnesses']+=1

# Exact C4-free affine-plane support pools, with arbitrary unequal row weight and
# virtual-column incidence partitions. A row is a point; column (a,b) is line
# y=a*x+b. Distinct points share at most one listed direction.
for P,s0 in [(5,2),(5,3),(7,3),(7,4),(11,4),(11,5),(13,5),(17,6)]:
    for rep in range(3):
        rows={}
        for x,y in product(range(P),repeat=2):
            i=x*P+y
            degree=s0 if rep<2 else rng.randrange(1,s0+1)
            supp=rng.sample(range(s0),degree)
            common=rng.randrange(1,5)
            rows[i]={a*P+(y-a*x)%P:((rng.choice((-1,1))*common,0) if rep==0 else (rng.choice((-1,1))*rng.randrange(1,8),rng.randrange(-5,6))) for a in supp}
        n0=len(rows); k=s0*P; s=s0
        # All pairwise support intersections are checked on original columns.
        for u,v in combinations(rows,2):
            assert len(set(rows[u])&set(rows[v]))<=1
            checks['literal_C4_free_row_pairs']+=1
        Delta=-(-s*n0//k)
        cols=defaultdict(list)
        for i,row in rows.items():
            for j in row: cols[j].append(i)
        for delta in (Delta,max(1,Delta//2)):
            vcols=[]; incident=defaultdict(list); fs={}
            for j,V in sorted(cols.items()):
                V=list(V); rng.shuffle(V)
                for g in range(0,len(V),delta):
                    L=V[g:g+delta]
                    L.sort(key=lambda i:F(sq(rows[i][j]),sum(sq(v) for v in rows[i].values())),reverse=True)
                    v=len(vcols); vcols.append((j,L))
                    for l,i in enumerate(L):
                        incident[i].append(v);fs[i,v]=tuple(L[:l])
            assert len(vcols)<=k+F(s*n0,delta)
            if delta==Delta: assert len(vcols)<=2*k
            for i,V in incident.items():
                assert len(V)==len(rows[i])
                bank=[set(fs[i,v]) for v in V]
                assert sum(len(a) for a in bank)==len(set().union(*bank))
                for v in V:
                    j,L=vcols[v]
                    for l in fs[i,v]:
                        assert F(sq(rows[l][j]),sum(sq(a) for a in rows[l].values()))>=F(sq(rows[i][j]),sum(sq(a) for a in rows[i].values()))
                        checks['literal_rank_weight_inequalities']+=1
                checks['actual_disjoint_branch_reservoirs']+=1
            # Exact product analogue of log-rank ledger: product max(1,T/l)
            # is bounded by 3^ceil(T), from the integral and exp(1)<3.
            for T in (F(3,2),F(7,3),F(P,2),F(P+1),F(2*P)):
                cT=-(-T.numerator//T.denominator)
                global_def=F(1)
                row_def=defaultdict(lambda:F(1))
                for v,(j,L) in enumerate(vcols):
                    a=prod(max(F(1),T/l) for l in range(1,len(L)))
                    assert a<=3**cT
                    global_def*=a
                    for l,i in enumerate(L):
                        if l: row_def[i]*=max(F(1),T/l)
                    checks['exact_log_deficit_product_bounds']+=1
                assert global_def==prod(row_def.values())<=3**(cT*len(vcols))
                checks['global_ledger_products']+=1
            neigh={i:{i}|set().union(*(set(vcols[v][1]) for v in V)) for i,V in incident.items()}
            assert all(len(N)<=1+s*delta for N in neigh.values())
            for i,N in neigh.items():
                assert all(i in neigh[j] for j in N)
                conflicts=set().union(*(neigh[j] for j in N))
                assert len(conflicts)<=(1+s*delta)**2
                checks['literal_neighborhood_conflict_bounds']+=1
            U=set(neigh); I=[]
            while U:
                i=min(U);I.append(i)
                U-=set().union(*(neigh[j] for j in neigh[i]))
            assert all(not neigh[i]&neigh[j] for i,j in combinations(I,2))
            assert len(I)*(1+s*delta)**2>=len(neigh)
            checks['literal_independent_neighborhood_packings']+=1
            # Every candidate conflict cap is verified on actual supports, not
            # on virtual columns. Generate and test real/complex witnesses.
            for i,V in incident.items():
                if any(not fs[i,v] for v in V): continue
                for a,b in combinations(V,2):
                    j,_=vcols[a]; h,_=vcols[b]
                    for l in fs[i,a]:
                        bad=sum(bool((set(rows[l])-{j})&(set(rows[t])-{h})) for t in fs[i,b])
                        assert bad<=s-1
                        checks['actual_cross_branch_candidate_conflict_caps']+=1
                    q=min(2,len(fs[i,a]),len(fs[i,b]))
                    LA=list(combinations(fs[i,a],q));LB=list(combinations(fs[i,b],q))
                    # exact expected number of bad selected pairs from uniform q-subsets
                    # Count each physical conflict pair and its exact q-subset
                    # multiplicity; verify by direct enumeration for small lists.
                    edges=sum(bool((set(rows[l])-{j})&(set(rows[t])-{h})) for l in fs[i,a] for t in fs[i,b])
                    total=edges*comb(len(fs[i,a])-1,q-1)*comb(len(fs[i,b])-1,q-1)
                    if len(LA)*len(LB)<=36:
                        brute=sum(sum(bool((set(rows[l])-{j})&(set(rows[t])-{h})) for l in L for t in R) for L in LA for R in LB)
                        assert total==brute
                    assert F(total,len(LA)*len(LB))<=F(q*q*(s-1),len(fs[i,b]))
                    checks['exact_conditional_pair_expectations']+=1
                for q in (1,2):
                    if any(len(fs[i,v])<q for v in V): continue
                    for trial in range(4):
                        leaves={vcols[v][0]:rng.sample(fs[i,v],q) for v in V}
                        good=True; seen=set(rows[i])
                        for j,L in leaves.items():
                            for l in L:
                                outer=set(rows[l])-{j}
                                if outer&seen: good=False
                                seen.update(outer)
                        if good: actual_check(rows,i,leaves)

# Large literal clean weighted stars, including genuine q>=4Ms/alpha full
# cancellation scale as a scalar bound; common root magnitudes are equal and
# leaves have at least its normalized branch weight.
for s in (1,2,3,5,8):
    for q in (1,4,13,64,256):
        root={j:(1,1) for j in range(s)}; rows={0:root}; ls={}; nxt=s
        for j in root:
            L=[]
            for _ in range(q):
                i=len(rows);L.append(i)
                amp=rng.randrange(1,9)
                r={j:(amp,-amp)}
                for v in range(s-1):
                    r[nxt]=(rng.randrange(-amp,amp+1),0);nxt+=1
                rows[i]={j:a for j,a in r.items() if a!=(0,0)}
            ls[j]=L
        actual_check(rows,0,ls)

# Independent Bernoulli reservoir inclusion conditional on a successful count;
# exact subset mass, and monotone binomial tail with explicit coarse 8^-q guard.
for m in range(2,9):
    for q in range(1,m+1):
        for p in (F(1,5),F(1,3),F(1,2)):
            mass=Counter()
            for bits in product((0,1),repeat=m):
                L=tuple(i for i,v in enumerate(bits) if v)
                t=len(L)
                if t>=q:
                    w=p**t*(1-p)**(m-t)/comb(t,q)
                    for J in combinations(L,q): mass[J]+=w
            tail=sum(F(comb(m,t))*p**t*(1-p)**(m-t) for t in range(q,m+1))
            assert len(mass)==comb(m,q) and len(set(mass.values()))==1
            assert sum(mass.values())==tail
            checks['literal_conditional_bernoulli_subset_mass']+=1
for m in range(1,101):
    for q in range(1,min(m,9)+1):
        for p in (F(1,101),F(1,31),F(1,5),F(1,2)):
            p2=min(p,F(q,m))
            mass=comb(m,q)*p2**q*(1-p2)**(m-q)
            assert mass>=F(1,8)**q*min(F(1),F(m)*p/q)**q
            checks['exact_binomial_mass_guards']+=1

print(json.dumps(dict(sorted(checks.items())),indent=2,sort_keys=True))
