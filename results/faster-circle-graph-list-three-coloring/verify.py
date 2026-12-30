#!/usr/bin/env python3
"""Finite exact checks of triple-region diagonal bounds and actual chord DP.
No external libraries, random color sampling used only with fixed fixture seed.
"""
from collections import Counter, defaultdict
from itertools import product, permutations, combinations
from functools import lru_cache
import random, json

C=Counter()
PALETTE=(0,1,2)
T=((1,3,6,6),(1,3,6,4),(1,3,4,3),(1,2,3,1))


def transition_checks():
    W=(1,1,2,2) # squares of the positive diagonal weights
    for a,b in product(range(4),repeat=2):
        assert T[a][b]**2*W[a]<=18*W[b]
        C['exact_weighted_transition_inequalities']+=1
    for q in (1,2,3):
        P=tuple(range(q)); M=[[0]*(q+1) for _ in P+(q,)]
        for a,b in product(range(q+1),repeat=2):
            for x,y in product(combinations(range(5),a),combinations(range(5),b)):
                for ca in permutations(P,a):
                    count=0
                    for cb in permutations(P,b):
                        ok=True
                        for j,c in enumerate(cb):
                            if c in ca:
                                i=ca.index(c)
                                if not (x[i]<=y[j]<=x[i]+1):ok=False; break
                        C['literal_consecutive_diagonal_assignment_checks']+=1
                        if ok: count+=1
                    M[a][b]=max(M[a][b],count)
                    assert count<=(T[a][b] if q==3 else q)
                    C['actual_transition_bound_checks']+=1
        if q==3: assert tuple(map(tuple,M))==T
        else: assert all(z<=q for L in M for z in L)
        C['complete_transition_matrices']+=1


def endpoints(word):
    ep=defaultdict(list)
    for i,x in enumerate(word): ep[x].append(i)
    assert all(len(v)==2 for v in ep.values())
    return {x:tuple(p) for x,p in ep.items()}


def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b


def partition(L,region):
    out=defaultdict(list)
    def go(a,b):
        j=region[a]
        if all(region[k]==j for k in range(a,b)):
            out[j].append((a,b)); return
        assert b-a>=2
        m=(a+b)//2; go(a,m); go(m,b)
    go(0,L)
    assert sum(b-a for v in out.values() for a,b in v)==L
    return out


def coarse(word,l,r):
    L=len(word); reg=tuple(0 if l<=j<r else 1 for j in range(L)); out=partition(L,reg)
    out[0].sort(); out[1].sort(key=lambda B: (B[0]-r)%L)
    block={p:(j,i) for j in (0,1) for i,(a,b) in enumerate(out[j],1) for p in range(a,b)}
    ep=endpoints(word); key={}
    for x,(a,b) in ep.items():
        u,v=block[a],block[b]
        if u[0]==v[0]: continue
        if u[0]==1:u,v=v,u
        key[x]=(u[1],v[1])
    keys=sorted(set(key.values())); pos={q:i for i,q in enumerate(keys)}
    return tuple(keys),{x:pos[q] for x,q in key.items()}


def fine(word,l,m,r):
    L=len(word); reg=tuple(0 if l<=j<m else 1 if m<=j<r else 2 for j in range(L)); out=partition(L,reg)
    out[0].sort();out[1].sort();out[2].sort(key=lambda B:(B[0]-r)%L)
    sizes=tuple(len(out[i]) for i in range(3)); k=sum(sizes); h=L.bit_length()-1
    assert k<=3*h
    block={p:(j,i) for j in range(3) for i,(a,b) in enumerate(out[j],1) for p in range(a,b)}
    ep=endpoints(word); groups=defaultdict(list)
    for x,(a,b) in ep.items():
        u,v=block[a],block[b]
        if u[0]==v[0]:continue
        if (u[0]+1)%3!=v[0]:u,v=v,u
        assert (u[0]+1)%3==v[0]
        groups[u[0],u[1],v[1]].append(x)
    K=tuple(sorted(groups)); G=tuple(tuple(groups[q]) for q in K)
    C['actual_fine_dyadic_partitions']+=1
    C['actual_fine_cross_chord_memberships']+=sum(map(len,G))
    return sizes,K,G,ep


@lru_cache(None)
def injections(q):
    return tuple(permutations(PALETTE,q))


@lru_cache(None)
def pair_enum(cells,masks):
    # cells sorted (i,j); masks in same order. Return literal cell assignment tuples.
    if not cells: return ((),)
    groups=defaultdict(list)
    for k,(i,j) in enumerate(cells): groups[i-j].append(k)
    first,last=min(groups),max(groups)
    cur=[-1]*len(cells); out=[]
    def go(d,prior):
        if d>last: out.append(tuple(cur)); return
        pp=groups[d]; k=len(pp)
        if k>3:return
        for zz in injections(k):
            if any(not masks[t] & (1<<c) for t,c in zip(pp,zz)):continue
            now={c:cells[t][0] for t,c in zip(pp,zz)}
            if any(c in prior and not (prior[c]<=i<=prior[c]+1) for c,i in now.items()):continue
            for t,c in zip(pp,zz): cur[t]=c
            go(d+1,now)
    go(first,{})
    C['actual_pair_diagonal_enumerations']+=1
    C['actual_pair_diagonal_sequences']+=len(out)
    return tuple(out)


@lru_cache(None)
def candidates(sizes,K):
    """All cutoff/step-compatible assignments. Cache the exact union by occupied cells."""
    if not K:return frozenset(((),))
    k=sum(sizes); n=len(K); num=3 if sizes[2] else 2
    idx={R:tuple(j for j,(P,a,b) in enumerate(K) if P==R) for R in range(3)}
    cells={R:tuple(K[j][1:] for j in idx[R]) for R in idx}
    seen=set(); result=set()
    if num==2:
        masks=(7,)*n; options=(masks,)
        C['literal_two_region_budgets']+=1
        assert 3*(sizes[0]+sizes[1]-1)<=3*k
    else:
        # For a fixed fixture, identical cell-availability masks need only be
        # enumerated once. We still visit every cutoff choice itself.
        opts=[]
        cut_choices=tuple(tuple(product(range(1,s+1),repeat=3)) for s in sizes)
        for cut in product(*cut_choices):
            C['literal_cutoff_budgets']+=1
            for c in PALETTE:
                total=sum(sizes[R]-cut[R][c]+cut[(R+1)%3][c] for R in range(3))
                assert total==k
            mask=tuple(sum(1<<c for c in PALETTE if a>=cut[R][c] and b<=cut[(R+1)%3][c]) for R,a,b in K)
            if 0 not in mask and mask not in seen:seen.add(mask);opts.append(mask)
        options=tuple(opts)
    for mask in options:
        seqs=[pair_enum(cells[R],tuple(mask[j] for j in idx[R])) for R in range(3)]
        for p in product(*seqs):
            a=[-1]*n
            for R,z in enumerate(p):
                for j,c in zip(idx[R],z):a[j]=c
            assert all(c>=0 for c in a)
            result.add(tuple(a)); C['actual_three_region_assignment_visits']+=1
    return frozenset(result)


def real_conflicts(G,ep):
    bad=False; E=[]
    for i,A in enumerate(G):
        for x,y in combinations(A,2):
            C['literal_intragroup_crossings']+=1
            if cross(ep[x],ep[y]):bad=True
        for j in range(i):
            yes=False
            for x,y in product(A,G[j]):
                C['literal_intergroup_chord_crossings']+=1
                if cross(ep[x],ep[y]):yes=True
            if yes:E.append((j,i))
    return bad,E


def proper_group_assignments(sizes,K,G,ep):
    bad,E=real_conflicts(G,ep)
    if bad:
        C['actual_internal_cross_rejections']+=1; return set()
    def ok(a):return all(a[i]!=a[j] for i,j in E)
    got={a for a in candidates(sizes,K) if ok(a)}
    direct=set()
    for a in product(PALETTE,repeat=len(K)):
        C['literal_cross_group_coloring_tests']+=1
        if not ok(a):continue
        direct.add(a)
        # Direct necessary cut and neighboring diagonal properties for actual geometry.
        for c in PALETTE:
            for R in range(3):
                inc=[j for (S,i,j),z in zip(K,a) if (S+1)%3==R and z==c]
                out=[i for (S,i,j),z in zip(K,a) if S==R and z==c]
                if inc and out:assert max(inc)<=min(out); C['actual_shared_cut_checks']+=1
            for R in range(3):
                A=sorted((i-j,i,j) for (S,i,j),z in zip(K,a) if S==R and z==c)
                assert len({d for d,i,j in A})==len(A)
                for (d,i,j),(e,x,y) in zip(A,A[1:]):
                    if e==d+1:assert i<=x<=i+1; C['actual_diagonal_step_checks']+=1
    assert got==direct
    C['complete_fine_assignment_oracle_agreements']+=1
    return got


def prepare_split(word,l,m,r,co):
    sizes,K,G,ep=fine(word,l,m,r)
    proper=proper_group_assignments(sizes,K,G,ep)
    keys_maps=[co[z] for z in ((l,m),(m,r),(l,r))]
    maps=[]
    for j,(keys,cm) in enumerate(keys_maps):
        L=[]
        for S in G:
            found={cm[x] for x in S if x in cm}
            assert all(x in cm for x in S) or all(x not in cm for x in S)
            assert len(found)<=1
            L.append(next(iter(found)) if found else -1)
            C['actual_fine_to_coarse_map_checks']+=1
        maps.append((len(keys),L))
    result=set()
    for A in proper:
        out=[]
        for n,M in maps:
            q=[-1]*n; ok=True
            for c,t in zip(A,M):
                if t<0:continue
                if q[t]>=0 and q[t]!=c: ok=False; break
                q[t]=c
            if not ok:break
            assert all(x>=0 for x in q)
            out.append(tuple(q))
        if len(out)==3:result.add(tuple(out));C['actual_cross_signature_lookups_generated']+=1
    return tuple(sorted(result))


def pad(word):
    n=len(word)//2; N=1
    while N<n:N*=2
    return tuple(word)+tuple(x for i in range(n,N) for x in (i,i)),n


def all_words(n):
    L=2*n; a=[-1]*L; out=[]
    def go(k):
        if k==n:out.append(tuple(a));return
        i=a.index(-1); a[i]=k
        for j in range(i+1,L):
            if a[j]<0:a[j]=k;go(k+1);a[j]=-1
        a[i]=-1
    if n:go(0)
    return tuple(out)


def prep(word):
    L=len(word); co={(a,b):coarse(word,a,b) for a in range(L) for b in range(a+1,L+1)}
    S={(a,m,b):prepare_split(word,a,m,b,co) for a in range(L) for b in range(a+2,L+1) for m in range(a+1,b)}
    return S,co


def solve(word,lists,S,co,inspect=False):
    L=len(word); D={}; ep=endpoints(word)
    for length in range(1,L+1):
        for a in range(L-length+1):
            b=a+length; out={}
            if length==1:
                x=word[a]; assert len(co[a,b][0])==1
                for c in lists[x]:out[(c,)]=None
            else:
                for m in range(a+1,b):
                    X=D[a,m];Y=D[m,b]
                    for x,y,z in S[a,m,b]:
                        C['literal_D P_table_lookups'.replace(' ','')]+=2
                        if x in X and y in Y and z not in out:out[z]=(m,x,y)
            D[a,b]=out
    def witness(a,b,s):
        if b==a+1:return {word[a]:s[0]}
        m,x,y=D[a,b][s]; X=witness(a,m,x); Y=witness(m,b,y)
        assert all(X[t]==Y[t] for t in X.keys()&Y.keys())
        C['actual_witness_shared_chord_checks']+=len(X.keys()&Y.keys())
        return X|Y
    if inspect:
        for (a,b),R in D.items():
            if not R:continue
            z=next(iter(R)); w=witness(a,b,z)
            assert set(word[a:b])==w.keys()
            assert all(w[x] in lists[x] for x in w)
            assert all(not cross(ep[x],ep[y]) or w[x]!=w[y] for x,y in combinations(w,2))
            assert all(w[x]==z[i] for x,i in co[a,b][1].items())
            C['actual_partial_witness_checks']+=1
    if not D[0,L]:return None
    assert set(D[0,L])=={()}
    w=witness(0,L,()); assert w.keys()==ep.keys()
    assert all(w[x] in lists[x] for x in w)
    for x,y in combinations(w,2):
        assert not cross(ep[x],ep[y]) or w[x]!=w[y]
        C['actual_complete_coloring_crossing_checks']+=1
    return w


def exact_brute(word,lists):
    ep=endpoints(word); n=len(ep); G=[(x,y) for x,y in combinations(range(n),2) if cross(ep[x],ep[y])]
    for a in product(*lists):
        C['literal_bruteforce_list_assignments']+=1
        if all(a[x]!=a[y] for x,y in G):return a
    return None


def small_all():
    rng=random.Random(301541); subsets=tuple(tuple(i for i in PALETTE if mask&(1<<i)) for mask in range(1,8))
    for n in range(1,5):
        for wi,w0 in enumerate(all_words(n)):
            w,n0=pad(w0); S,co=prep(w); C['actual_exhaustive_chord_diagrams']+=1
            if n<=3:LL=list(product(subsets,repeat=n))
            else:LL=[tuple(PALETTE for _ in range(n))]+[tuple(rng.choice(subsets) for _ in range(n)) for _ in range(32)]
            LL.append(((),)+tuple(PALETTE for _ in range(n-1)))
            N=len(w)//2
            for j,L in enumerate(LL):
                actual=exact_brute(w0,L)
                test=L+(PALETTE,)*(N-n)
                got=solve(w,test,S,co,j==0)
                assert (got is None)==(actual is None)
                C['complete_list_coloring_oracle_agreements']+=1
                if got is not None: C['successful_literal_coloring_witnesses']+=1


def larger():
    rng=random.Random(301542)
    for n in (5,6,7,8):
        for j in range(12):
            perm=[x for i in range(n) for x in (i,i)]
            rng.shuffle(perm); w,_=pad(perm); L=len(w)
            # Four balanced/padded split forms and a smaller sample of three odd cuts.
            if j<8:
                a,m,b=rng.choice(((0,L//4,L),(0,L//2,L),(L//4,L//2,3*L//4),(0,L//4,L//2),(L//2,3*L//4,L)))
            else:
                a,m,b=sorted(rng.sample(range(1,L,2),3))
            C['actual_larger_chord_splits']+=1
            co={(x,y):coarse(w,x,y) for x,y in ((a,m),(m,b),(a,b))}
            R=prepare_split(w,a,m,b,co)
            C['larger_split_three_signature_transitions']+=len(R)

if __name__=='__main__':
    transition_checks(); small_all(); larger()
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
