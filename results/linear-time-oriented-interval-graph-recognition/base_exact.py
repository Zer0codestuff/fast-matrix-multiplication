#!/usr/bin/env python3
"""Finite exact cross-check of the parity and literal endpoint construction.
The tiny test harness enumerates seed endpoint orders and PQ trees rather than
implementing the two credited production subroutines. Standard Python only.
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import random, json

C = Counter()

@lru_cache(None)
def pairs(n):
    return tuple(combinations(range(n), 2))

@lru_cache(None)
def words(n):
    out = []
    def go(opened, closed, seq):
        if len(seq) == 2*n:
            out.append(tuple(seq)); return
        for i in range(n):
            if i not in opened:
                go(opened | {i}, closed, seq+[(i,0)])
            elif i not in closed:
                go(opened, closed | {i}, seq+[(i,1)])
    go(set(),set(),[])
    return tuple(out)


def geom(n, word, signs):
    ep = {z:i for i,z in enumerate(word)}
    out = []
    for i,j in pairs(n):
        li,ri,lj,rj = ep[i,0],ep[i,1],ep[j,0],ep[j,1]
        if ri < lj or rj < li:
            out.append(0)
        elif signs[i] != signs[j] or (li < lj < rj < ri) or (lj < li < ri < rj):
            out.append(1)
        else:
            out.append(2 if (li < lj)==(signs[i]==1) else 3)
    return tuple(out)


def cells(word):
    a = set(); out=[frozenset()]
    for i,e in word:
        if e==0: a.add(i)
        else: a.remove(i)
        out.append(frozenset(a))
    return tuple(out)


def max_clique_order(word):
    cc=cells(word); ss=set(cc)
    maxima={z for z in ss if z and not any(z < w for w in ss)}
    return tuple(dict.fromkeys(z for z in cc if z in maxima))


def direct_oracle(n):
    result=defaultdict(set)
    for w in words(n):
        co=max_clique_order(w)
        for s in product((1,-1),repeat=n):
            g=geom(n,w,s)
            result[g].add((s,co))
            C['physical_labeled_representations']+=1
    return result


def cliques(n, g):
    adj={z for z,t in zip(pairs(n),g) if t}
    q=[frozenset(s) for i in range(1,n+1) for s in combinations(range(n),i)
       if all(z in adj for z in combinations(s,2))]
    return tuple(sorted((s for s in q if not any(s<t for t in q)),key=lambda s:tuple(sorted(s))))


def supports(n, qs):
    return tuple(frozenset(i for i,k in enumerate(qs) if v in k) for v in range(n))


def orders(ss, k):
    out=[]
    for o in permutations(range(k)):
        pos={a:i for i,a in enumerate(o)}
        ok=all(max(pos[x] for x in s)-min(pos[x] for x in s)+1==len(s) for s in ss)
        C['clique_permutation_tests']+=1
        if ok: out.append(o)
    return tuple(out)


def comp_data(n,g,ss):
    adj=[[] for _ in range(n)]; arcs=[]
    for (i,j),t in zip(pairs(n),g):
        if t>=2:
            adj[i].append(j); adj[j].append(i)
            arcs.append((i,j) if t==2 else (j,i))
    comps=[]; idx=[-1]*n
    for v in range(n):
        if idx[v]>=0: continue
        ci=len(comps); st=[v]; idx[v]=ci; L=[]
        while st:
            x=st.pop(); L.append(x)
            for y in adj[x]:
                if idx[y]<0: idx[y]=ci; st.append(y)
        comps.append(tuple(sorted(L)))
    unions=[frozenset().union(*(ss[v] for v in L)) for L in comps]
    def inner(i,j):
        return all(unions[i] <= ss[v] or not (unions[i]&ss[v]) for v in comps[j])
    conflicts=[]
    for i,j in pairs(len(comps)):
        if unions[i]&unions[j] and not (inner(i,j) or inner(j,i)):
            conflicts.append((i,j))
        C['component_pair_checks']+=1
    constraints=[]
    for u,v in arcs:
        a,b=ss[u],ss[v]
        assert a&b and idx[u]==idx[v]
        if a==b: continue
        if a<b: A,B,inner_side=a,b-a,0
        elif b<a: A,B,inner_side=a-b,b,1
        else: A,B,inner_side=a-b,b-a,None
        assert A and B and not A&B
        constraints.append((idx[u],A,B,inner_side,a,b))
    rank=sorted(range(len(comps)),key=lambda i:(-len(unions[i]),
                    not all(ss[v]==unions[i] for v in comps[i]),i))
    rank={i:j for j,i in enumerate(rank)}
    return comps,idx,unions,conflicts,constraints,rank,arcs


@lru_cache(None)
def seed(localn, localg, patterns):
    for w in words(localn):
        if geom(localn,w,(1,)*localn) != localg: continue
        C['seed_cell_checks']+=len(patterns)
        cc=set(cells(w))
        if all(z in cc for z in patterns): return w
    return None


def seeds_for(n,g,qs,comps):
    all_g=dict(zip(pairs(n),g)); out=[]
    for L in comps:
        localg=tuple(all_g[i,j] for i,j in combinations(L,2))
        patterns=tuple(frozenset(i for i,v in enumerate(L) if v in K) for K in qs)
        w=seed(len(L),localg,patterns)
        if w is None: return None
        out.append(tuple((L[i],e) for i,e in w))
    return out


def build(n,g,ss,D,seeds,s,o):
    comps,idx,unions,conflicts,cons,rank,arcs=D
    pos={x:i for i,x in enumerate(o)}
    keys=[]
    for ci,L in enumerate(comps):
        w=seeds[ci]
        if s[ci]==-1:
            w=tuple((v,1-e) for v,e in reversed(w))
        ep={z:i for i,z in enumerate(w)}
        for v in L:
            a=min(pos[x] for x in ss[v]); b=max(pos[x] for x in ss[v])
            keys.append(((a,0,s[ci],rank[ci],ep[v,0]),(v,0)))
            keys.append(((b,1,s[ci],-rank[ci],ep[v,1]),(v,1)))
    word=tuple(z for key,z in sorted(keys))
    signs=tuple(s[idx[v]] for v in range(n))
    assert geom(n,word,signs)==g
    C['actual_transported_pair_labels']+=len(pairs(n))
    C['actual_transported_representations']+=1
    return word,signs


def direct_pairs(n,ss,D,order_list):
    comps,idx,unions,conflicts,cons,rank,arcs=D
    out=set()
    for o in order_list:
        pos={v:j for j,v in enumerate(o)}
        for sc in product((1,-1),repeat=len(comps)):
            C['literal_sign_order_tests']+=1
            if any(sc[i]==sc[j] for i,j in conflicts): continue
            good=True
            # Independent test on first and last clique positions, not A/B sets.
            for u,v in arcs:
                a,b=ss[u],ss[v]
                aa,ab=min(pos[x] for x in a),max(pos[x] for x in a)
                ba,bb=min(pos[x] for x in b),max(pos[x] for x in b)
                ok=(aa<=ba and ab<=bb) if sc[idx[u]]==1 else (aa>=ba and ab>=bb)
                if not ok: good=False; break
            if good: out.add((sc,o))
    return out

# A fixture-level PQ-tree is either a labeled leaf (int), or ('P'/'Q',children).
@lru_cache(None)
def tree_orders(t):
    if isinstance(t,int): return ((t,),)
    kind,ch=t; L=[]
    seqs=permutations(ch) if kind=='P' else (ch,tuple(reversed(ch)))
    for seq in seqs:
        for order_parts in product(*(tree_orders(y) for y in seq)):
            L.append(tuple(v for a in order_parts for v in a))
    assert len(L)==len(set(L))
    return tuple(L)

@lru_cache(None)
def leaves(t):
    if isinstance(t,int): return frozenset((t,))
    return frozenset().union(*(leaves(y) for y in t[1]))

@lru_cache(None)
def partitions(L):
    if not L: return ((),)
    v=L[0]; out=[]
    for p in partitions(L[1:]):
        out.append(((v,),)+p)
        for i in range(len(p)):
            out.append(p[:i]+((v,)+p[i],)+p[i+1:])
    return tuple(tuple(sorted(p)) for p in out)

@lru_cache(None)
def all_trees(L):
    if len(L)==1: return (L[0],)
    out=[]
    for p in partitions(L):
        if len(p)<2: continue
        for ch in product(*(all_trees(B) for B in p)):
            out.append(('P',ch))
            if len(ch)>2:
                for order in permutations(range(len(ch))):
                    if order < tuple(reversed(order)):
                        out.append(('Q',tuple(ch[i] for i in order)))
    return tuple(out)

@lru_cache(None)
def find_tree(order_list):
    k=len(order_list[0]); want=set(order_list)
    for t in all_trees(tuple(range(k))):
        if set(tree_orders(t))==want: return t
    raise AssertionError(('fixture PQ family not found',order_list))


def compile_parity(t, D):
    comps,idx,unions,conflicts,cons,rank,arcs=D
    nodes={}; info={}; loc={}
    def scan(u,p=()):
        if isinstance(u,int): loc[u]=p; return
        nodes[p]=u
        for i,v in enumerate(u[1]): scan(v,p+(i,))
    scan(t)
    def lca(a,b):
        x,y=loc[a],loc[b]; k=0
        while x[k]==y[k]: k+=1
        return x[:k],x[k],y[k]
    var={('s',i) for i in range(len(comps))}
    var.update(('q',p) for p,u in nodes.items() if u[0]=='Q')
    edges=[(('s',i),('s',j),-1) for i,j in conflicts]
    marked=defaultdict(set)
    for i,A,B,side,S,T in cons:
        for a,b in product(sorted(A),sorted(B)):
            p,j,k=lca(a,b); u=nodes[p]
            C['actual_lca_arc_comparisons']+=1
            if u[0]=='Q':
                edges.append((('s',i),('q',p),1 if j<k else -1))
            else:
                assert side is not None, ('incomparable arc at P',t,S,T)
                v=j if side==0 else k
                Small,Large=(S,T) if side==0 else (T,S)
                assert Small<=leaves(u[1][v]) and leaves(u)<=Large
                C['physical_extreme_support_checks']+=1
                marked[p].add(v)
                var.add(('p',p,v))
                edges.append((('s',i),('p',p,v),1 if side==0 else -1))
    for p,mark in marked.items():
        if len(mark)>2:
            C['three_extreme_rejections']+=1; return set(),0
        if len(mark)==2:
            j,k=sorted(mark); edges.append((('p',p,j),('p',p,k),-1))
    adj=defaultdict(list)
    for v,w,k in edges:
        adj[v].append((w,k)); adj[w].append((v,k))
    base={}; CC=[]
    for v in sorted(var):
        if v in base: continue
        base[v]=1; st=[v]; group=[]
        while st:
            v=st.pop(); group.append(v)
            for w,k in adj[v]:
                target=base[v]*k; C['actual_parity_edges']+=1
                if w in base:
                    if base[w]!=target:
                        C['contradictory_parity_rejections']+=1; return set(),0
                else: base[w]=target; st.append(w)
        CC.append(group)
    count=1<<len(CC)
    for p,u in nodes.items():
        if u[0]=='P':
            d=len(u[1])-len(marked[p])
            for j in range(2,d+1): count*=j
    result=set()
    for flips in product((1,-1),repeat=len(CC)):
        val={v:base[v]*f for f,group in zip(flips,CC) for v in group}
        sc=tuple(val['s',i] for i in range(len(comps)))
        def rotations(u,p=()):
            if isinstance(u,int): return ((u,),)
            kind,ch=u
            if kind=='Q':
                oo=(tuple(range(len(ch))) if val['q',p]==1 else tuple(reversed(range(len(ch)))),)
            else:
                first=tuple(v for v in sorted(marked[p]) if val['p',p,v]==1)
                last=tuple(v for v in sorted(marked[p]) if val['p',p,v]==-1)
                assert len(first)<=1 and len(last)<=1
                oo=tuple(first+q+last for q in permutations([j for j in range(len(ch)) if j not in marked[p]]))
            return tuple(tuple(v for z in parts for v in z) for q in oo
                         for parts in product(*(rotations(ch[i],p+(i,)) for i in q)))
        for o in rotations(t):
            assert (sc,o) not in result
            result.add((sc,o)); C['actual_parity_rotation_pairs']+=1
    assert len(result)==count
    C['factorial_count_checks']+=1
    return result,count


def exhaust():
    for n in range(1,5):
        O=direct_oracle(n)
        C[f'physical_distinct_graphs_n{n}']=len(O)
        for g in product(range(4),repeat=len(pairs(n))):
            C['all_mixed_graphs']+=1
            qs=cliques(n,g); ss=supports(n,qs)
            order_list=orders(ss,len(qs))
            exact=O.get(g,set())
            if not order_list:
                assert not exact; continue
            D=comp_data(n,g,ss); cp,idx,*_=D
            sd=seeds_for(n,g,qs,cp)
            if sd is None:
                assert not exact; C['seed_rejections']+=1; continue
            t=find_tree(order_list)
            R,count=compile_parity(t,D)
            D0=direct_pairs(n,ss,D,order_list)
            assert R==D0
            actual=set()
            for sc,o in R:
                w,signs=build(n,g,ss,D,sd,sc,o)
                co=tuple(qs[i] for i in o)
                assert max_clique_order(w)==co
                actual.add((signs,co))
            assert actual==exact and count==len(exact)
            C['exhaustive_pair_oracle_agreements']+=1
            if actual: C['feasible_mixed_graphs']+=1


def random_case(rng,t,case):
    OO=tree_orders(t); k=len(OO[0]); L=sorted(leaves(t))
    assert L==list(range(k))
    good=[]
    for j in range(1,k+1):
        for s in combinations(L,j):
            S=frozenset(s)
            if all(max(o.index(v) for v in S)-min(o.index(v) for v in S)+1==len(S) for o in OO): good.append(S)
    # Private single-clique vertices make precisely these k maximal cliques.
    extra=1+rng.randrange(3)
    ss=tuple(frozenset((i,)) for i in L)+tuple(rng.choice(good) for _ in range(extra))
    n=len(ss); qs=[frozenset(v for v in range(n) if i in ss[v]) for i in L]
    o=rng.choice(OO); pos={i:j for j,i in enumerate(o)}
    # A true random physical endpoint order and signs, with heterogeneous tie slots.
    keys=[]
    for v,S in enumerate(ss):
        keys.append(((min(pos[i] for i in S),0,rng.randrange(1<<20),v),(v,0)))
        keys.append(((max(pos[i] for i in S),1,rng.randrange(1<<20),v),(v,1)))
    w=tuple(z for k,z in sorted(keys)); s=tuple(rng.choice((1,-1)) for _ in range(n))
    g=geom(n,w,s); assert set(max_clique_order(w))==set(qs)
    if case%2:
        g=tuple(rng.choice((1,2,3)) if z else 0 for z in g)
    D=comp_data(n,g,ss); R,count=compile_parity(t,D); E=direct_pairs(n,ss,D,OO)
    assert R==E and count==len(E)
    C['mixed_PQ_test_cases']+=1
    if case%2==0:
        cp,idx,*_=D; sc=tuple(s[L[0]] for L in cp)
        assert (sc,o) in R
        # A local seed formed from this physical witness; strip vertices outside C.
        sd=[]
        for ci,L in enumerate(cp):
            z=tuple((v,e) for v,e in w if v in L)
            if sc[ci]==-1: z=tuple((v,1-e) for v,e in reversed(z))
            sd.append(z)
        # Every legal sign/rotation pair works with exactly the same local seeds.
        for sc0,o0 in list(sorted(R))[:32]:
            w0,s0=build(n,g,ss,D,sd,sc0,o0)
            assert max_clique_order(w0)==tuple(qs[i] for i in o0)


def stress():
    rng=random.Random(920261230)
    trees=(('P',(0,1,2,3)),('Q',(0,1,2,3,4)),
           ('P',(('Q',(0,1,2)),3,4)),('Q',(('P',(0,1,2)),3,4)),
           ('P',(('P',(0,1)),('Q',(2,3,4)),5)),
           ('Q',(('P',(0,1,2)),('Q',(3,4,5)),6)),
           ('P',(0,('Q',(1,('P',(2,3)),4)),5)))
    for t in trees:
        for j in range(40): random_case(rng,t,j)
    # Explicit >=3 distinct extreme children at one P-node: one interval covers
    # all clique anchors and has an arc to each of three private singleton intervals.
    t=('P',(0,1,2)); ss=(frozenset((0,)),frozenset((1,)),frozenset((2,)),frozenset((0,1,2)))
    g=(0,0,2,0,2,2); D=comp_data(4,g,ss)
    R,count=compile_parity(t,D); E=direct_pairs(4,ss,D,tree_orders(t))
    assert R==E==set() and count==0
    C['explicit_extreme_boundary']+=1

if __name__=='__main__':
    exhaust(); stress()
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
