#!/usr/bin/env python3
"""Exact independent compiler tests. base_exact.py is the prior public test
harness, copied literally. No production MPQ or static tree library needed.
"""
from collections import defaultdict, Counter
from itertools import product, permutations, combinations
import random, json
import base_exact as B

C=Counter()


def tree_info(t):
    n={}; loc={}
    def go(u,p=()):
        n[p]=u
        if isinstance(u,int): loc[u]=p
        else:
            for i,y in enumerate(u[1]): go(y,p+(i,))
    go(t)
    leaf_order=tuple(sorted(loc,key=loc.get))
    return n,loc,leaf_order


def intervals(ss,o):
    pos={x:i for i,x in enumerate(o)}
    out=[]
    for S in ss:
        l=min(pos[x] for x in S); r=max(pos[x] for x in S)
        assert set(o[l:r+1])==S
        out.append((l,r))
    return out


def flag_conflicts(n,g,ss,D,o):
    cp,idx,unions,conflicts,*_=D
    z=intervals(ss,o); U=intervals(unions,o)
    buckets=[[] for _ in cp]
    def contains(a,b): return a[0]<=b[0] and b[1]<=a[1]
    for (u,v),lab in zip(B.pairs(n),g):
        i,j=idx[u],idx[v]
        if lab and i!=j:
            x,y=not contains(z[u],U[j]),not contains(z[v],U[i])
            if i>j: i,j,x,y=j,i,y,x
            buckets[i].append((j,x,y)); C['literal_cross_edge_flags']+=2
    scratch={}; F=[]
    for i,rec in enumerate(buckets):
        for j,x,y in rec:
            a,b=scratch.get(j,(False,False)); scratch[j]=(a or x,b or y)
        for j,(a,b) in scratch.items():
            if a and b: F.append((i,j))
        scratch.clear()
    assert sorted(F)==sorted(conflicts)
    C['component_predicate_oracle_checks']+=len(cp)*(len(cp)-1)//2
    return F


def compressed_patterns(n,g,ss,D,o):
    cp,idx,*_=D; z=intervals(ss,o); ks=len(o); out=[]; all_g=dict(zip(B.pairs(n),g))
    events=[[] for _ in range(ks+1)]
    for u,(l,r) in enumerate(z):
        events[l].append((idx[u],u,1)); events[r+1].append((idx[u],u,-1))
    run=[[] for _ in cp]
    for k,L in enumerate(events):
        for ci,u,op in L: run[ci].append((k,u,op))
    for ci,L in enumerate(cp):
        ev=run[ci]; pos={v:j for j,v in enumerate(L)}; i=0; active=set(); patterns=[]; starts=[]
        charge=Counter(); emitted=0; runs=[]
        while i<len(ev):
            k=ev[i][0]; old=set(active); plus=[]; minus=[]
            while i<len(ev) and ev[i][0]==k:
                _,u,op=ev[i]; i+=1
                if op==1: plus.append(u); active.add(u)
                else: minus.append(u); active.remove(u)
            if active:
                q=plus[0] if plus else minus[0]
                charge[q,bool(plus)]+=1; assert charge[q,bool(plus)]==1
                assert all(u==q or all_g[min(u,q),max(u,q)] for u in active)
                if not plus: assert active<=old
                patterns.append(frozenset(pos[u] for u in active)); emitted+=len(active)
            runs.append((k,frozenset(pos[u] for u in active)))
        mC=sum(bool(all_g[u,v]) for u,v in combinations(L,2))
        assert emitted<=len(L)+4*mC
        for k,cl in enumerate(o):
            actual=frozenset(pos[u] for u in L if cl in ss[u]); rr=[P for x,P in runs if x<=k]
            P=rr[-1] if rr else frozenset(); assert P==actual
            assert not P or P in patterns
            C['physical_seed_label_pattern_checks']+=1
        C['compressed_anchor_incidence_count']+=emitted
        C['compressed_seed_input_size_checks']+=1
        out.append(tuple(patterns))
    return out


def compact_seeds(n,g,ss,D,o):
    cp=D[0]; patterns=compressed_patterns(n,g,ss,D,o); all_g=dict(zip(B.pairs(n),g)); out=[]
    for L,pat in zip(cp,patterns):
        localg=tuple(all_g[u,v] for u,v in combinations(L,2))
        w=B.seed(len(L),localg,pat)
        if w is None: return None
        out.append(tuple((L[i],e) for i,e in w))
    return out


def desc_all(t,ss):
    nodes,loc,o=tree_info(t); I=intervals(ss,o); desc=[]
    for S,(l,r) in zip(ss,I):
        a,b=loc[o[l]],loc[o[r]]; i=0
        while i<min(len(a),len(b)) and a[i]==b[i]: i+=1
        z=a[:i]; u=nodes[z]
        if isinstance(u,int):
            assert S=={u}; l0=r0=None; full=True
        else:
            l0=a[i]; r0=b[i]; k=len(u[1]); assert l0<r0
            assert S==frozenset().union(*(B.leaves(x) for x in u[1][l0:r0+1]))
            full=l0==0 and r0==k-1
            if u[0]=='P': assert full
        desc.append((z,l0,r0,full)); C['physical_MPQ_descriptor_checks']+=1
    return nodes,loc,o,I,desc


def base_vars(nodes,D):
    return {('s',i) for i in range(len(D[0]))}|{('q',p) for p,u in nodes.items() if not isinstance(u,int) and u[0]=='Q'}


def finalize_marked(marked,edges):
    for p,M in marked.items():
        if len(M)>2:return False
        if len(M)==2:
            a,b=sorted(M); edges.append((('p',p,a),('p',p,b),-1))
    return True


def literal_graph(t,D):
    nodes,loc,o=tree_info(t); V=base_vars(nodes,D); edges=[(('s',i),('s',j),-1) for i,j in D[3]]; mark=defaultdict(set)
    for c,A,Bs,side,S,T in D[4]:
        for a,b in product(sorted(A),sorted(Bs)):
            x,y=loc[a],loc[b]; j=0
            while x[j]==y[j]: j+=1
            p=x[:j]; i,k=x[j],y[j]; kind=nodes[p][0]
            C['literal_leaf_pair_constraints']+=1
            if kind=='Q': edges.append((('s',c),('q',p),1 if i<k else -1))
            else:
                assert side is not None
                which=i if side==0 else k
                Small,Large=(S,T) if side==0 else (T,S)
                assert Small<=B.leaves(nodes[p][1][which]) and B.leaves(nodes[p])<=Large
                q=('p',p,which); mark[p].add(which); V.add(q)
                edges.append((('s',c),q,1 if side==0 else -1))
    if not finalize_marked(mark,edges): return None
    return nodes,V,edges,mark


def compact_graph(t,ss,D,flags):
    nodes,loc,o,I,desc=desc_all(t,ss); cp,idx,*_=D; V=base_vars(nodes,D); edges=[(('s',i),('s',j),-1) for i,j in flags]; mark=defaultdict(set)
    # Queue offline ancestor stack lookups for nested strict-ancestor supports.
    todo=[]; req=defaultdict(list); answers={}; requests=0
    def enqueue(v,d):
        nonlocal requests
        k=requests; requests+=1; req[v].append((k,d)); return k
    for u,v in D[-1]:
        Zu,lu,ru,fu=desc[u]; Zv,lv,rv,fv=desc[v]; a,b=I[u],I[v]
        if a==b: assert ss[u]==ss[v]; continue
        A=(b[0]<=a[0] and a[1]<=b[1]); B0=(a[0]<=b[0] and b[1]<=a[1])
        assert A==(ss[u]<ss[v]) and B0==(ss[v]<ss[u])
        c=idx[u]; assert c==idx[v]
        if not A and not B0:
            assert Zu==Zv and nodes[Zu][0]=='Q'
            edges.append((('s',c),('q',Zu),1 if lu<lv else -1))
            C['compact_incomparable_Q_cases']+=1; continue
        small,large,side=(u,v,1) if A else (v,u,-1)
        z,l0,r0,full=desc[small]; Z,l1,r1,_=desc[large]
        if z==Z:
            assert nodes[z][0]=='Q'
            if l0==l1: bside=1
            elif r0==r1: bside=-1
            else: C['same_node_interior_rejects']+=1; return None
            edges.append((('s',c),('q',z),side*bside)); C['compact_same_Q_nested_cases']+=1
            continue
        assert z[:len(Z)]==Z and len(z)>len(Z)
        yy=enqueue(z,len(Z)+1)
        jj=enqueue(z,len(Z)+2) if len(z)>len(Z)+1 else None
        todo.append((c,side,z,Z,l0,r0,full,l1,r1,yy,jj))
    # Literal single DFS stack to answer the batch; no jump-pointer oracle.
    stack=[]
    def dfs(u,p=()):
        stack.append(p)
        for k,d in req[p]:
            answers[k]=stack[d]; assert stack[d]==p[:d]; C['offline_child_lookup_checks']+=1
        if not isinstance(u,int):
            for i,y in enumerate(u[1]): dfs(y,p+(i,))
        stack.pop()
    dfs(t)
    assert len(answers)==requests
    A=Counter(); Eq=Counter(); literalA=Counter(); literalEq=Counter()
    queries=[]
    def mark_p(p,k):
        mark[p].add(k); q=('p',p,k); V.add(q); return q
    for c,side,z,Z,l0,r0,full,l1,r1,yy,jj in todo:
        y=answers[yy]; k=y[-1]; u=nodes[Z]
        if u[0]=='P': edges.append((('s',c),mark_p(Z,k),side))
        else:
            if k==l1: bside=1
            elif k==r1: bside=-1
            else: C['top_Q_interior_rejects']+=1; return None
            edges.append((('s',c),('q',Z),side*bside))
        if not full:
            assert nodes[z][0]=='Q'
            if l0==0: bside=1
            elif r0==len(nodes[z][1])-1: bside=-1
            else: C['bottom_Q_interior_rejects']+=1; return None
            edges.append((('s',c),('q',z),side*bside))
        if z!=y:
            j=answers[jj]; assert j[:-1]==y and z[:len(j)]==j
            queries.append((z,y,j,c,side)); A[z]+=1; A[y]-=1; Eq[z]+=1; Eq[j]-=1
            edges.append((('s',c),('e',z),side)); C['compact_offline_path_queries']+=1
            # Independent explicit enumeration of what these differences must cover.
            w=z
            while w!=y:
                literalA[w]+=1
                if w!=j: literalEq[w]+=1
                w=w[:-1]; C['literal_query_edge_labels']+=1
        C['compact_distinct_node_nested_cases']+=1
    # One postorder; explicit counts are not used in compiler decisions.
    AA=A.copy(); EE=Eq.copy()
    for p in sorted(nodes,key=len,reverse=True):
        if p: AA[p[:-1]]+=AA[p]; EE[p[:-1]]+=EE[p]
        assert AA[p]==literalA[p] and EE[p]==literalEq[p]
        C['subtree_difference_oracle_checks']+=2
    assert AA[()]==EE[()]==0
    for p in nodes:
        if not p: continue
        assert AA[p]>=EE[p]>=0
        if AA[p]:
            state=('e',p); V.add(state); par=p[:-1]; u=nodes[par]; k=p[-1]
            if u[0]=='P': edges.append((state,mark_p(par,k),1))
            else:
                if k==0: bside=1
                elif k==len(u[1])-1: bside=-1
                else: C['intermediate_Q_interior_rejects']+=1; return None
                edges.append((state,('q',par),bside))
            C['compact_active_tree_edges']+=1
        if EE[p]:
            assert AA[p] and AA[p[:-1]] and p[:-1]
            edges.append((('e',p),('e',p[:-1]),1)); C['compact_adjacent_equalities']+=1
    if not finalize_marked(mark,edges): C['too_many_P_extremes']+=1; return None
    return nodes,V,edges,mark


def color_graph(G):
    if G is None: return None
    nodes,V,E,M=G; adj=defaultdict(list); label={}; groups=[]
    for u,v,k in E: assert u in V and v in V; adj[u].append((v,k)); adj[v].append((u,k))
    for v in sorted(V):
        if v in label: continue
        label[v]=1; st=[v]; grp=[]
        while st:
            u=st.pop(); grp.append(u)
            for v,k in adj[u]:
                b=label[u]*k
                if v not in label: label[v]=b; st.append(v)
                elif label[v]!=b: return None
        groups.append(grp)
    return label,groups


def relation(G,col):
    if col is None: return None
    label,groups=col; out=[]
    for grp in groups:
        g=sorted(v for v in grp if v[0]!='e')
        if g:
            out.append(tuple((v,label[v]*label[g[0]]) for v in g))
        else:
            raise AssertionError('spurious auxiliary-only state group')
    return tuple(sorted(out))


def pair_set(t,D,G,cl):
    if cl is None: return set(),0
    nodes,V,E,mark=G; label,groups=cl; out=set(); count=1<<len(groups)
    for p,u in nodes.items():
        if not isinstance(u,int) and u[0]=='P':
            for j in range(2,len(u[1])-len(mark[p])+1): count*=j
    for h in product((1,-1),repeat=len(groups)):
        x={v:label[v]*b for grp,b in zip(groups,h) for v in grp}; sc=tuple(x['s',i] for i in range(len(D[0])))
        def go(u,p=()):
            if isinstance(u,int): return ((u,),)
            kind,ch=u
            if kind=='Q': oo=(tuple(range(len(ch))) if x['q',p]==1 else tuple(reversed(range(len(ch)))),)
            else:
                f=tuple(k for k in sorted(mark[p]) if x['p',p,k]==1)
                l=tuple(k for k in sorted(mark[p]) if x['p',p,k]==-1)
                oo=tuple(f+z+l for z in permutations([k for k in range(len(ch)) if k not in mark[p]]))
            return tuple(tuple(v for a in pp for v in a) for o in oo for pp in product(*(go(ch[k],p+(k,)) for k in o)))
        for order in go(t): assert (sc,order) not in out; out.add((sc,order)); C['compact_generated_actual_pairs']+=1
    assert len(out)==count
    C['compact_factorial_count_checks']+=1
    return out,count


def fixed_orders(n,ss,D,t,R):
    nc=len(D[0]); target=defaultdict(set)
    for s,o in R: target[o].add(s)
    for o in B.tree_orders(t):
        I=intervals(ss,o); V={('s',i) for i in range(nc)}; K=('const',); V.add(K)
        E=[(('s',i),('s',j),-1) for i,j in D[3]]; ok=True
        for u,v in D[-1]:
            a,b=I[u],I[v]
            plus=a[0]<=b[0] and a[1]<=b[1]
            minus=a[0]>=b[0] and a[1]>=b[1]
            if not (plus or minus): ok=False; break
            if plus!=minus:E.append((('s',D[1][u]),K,1 if plus else -1))
        col=color_graph(({},V,E,{}) if ok else None); found=set()
        if col is not None:
            label,groups=col
            for flips in product((1,-1),repeat=len(groups)):
                x={v:label[v]*b for grp,b in zip(groups,flips) for v in grp}
                if x[K]==1: found.add(tuple(x['s',i] for i in range(nc)))
        assert found==target[o]
        C['fixed_clique_order_compiler_checks']+=1


def case(n,g,ss,t,D,enumerate_all=True):
    _,_,o=tree_info(t); flags=flag_conflicts(n,g,ss,D,o)
    G=compact_graph(t,ss,D,flags); L=literal_graph(t,D); cg=color_graph(G); cl=color_graph(L)
    assert relation(G,cg)==relation(L,cl)
    C['literal_projected_parity_relations']+=1
    if cg is not None: assert G[3]==L[3]
    if not enumerate_all: return
    R,count=pair_set(t,D,G,cg); E=B.direct_pairs(n,ss,D,B.tree_orders(t))
    assert R==E and count==len(E)
    fixed_orders(n,ss,D,t,R)
    return R


def exhaustive():
    for n in range(1,5):
        oracle=B.direct_oracle(n)
        for g in product(range(4),repeat=len(B.pairs(n))):
            qs=B.cliques(n,g); ss=B.supports(n,qs); O=B.orders(ss,len(qs)); actual=oracle.get(g,set())
            C['all_mixed_graphs']+=1
            if not O: assert not actual; continue
            D=B.comp_data(n,g,ss); t=B.find_tree(O); _,_,o=tree_info(t)
            cs=compact_seeds(n,g,ss,D,o); old=B.seeds_for(n,g,qs,D[0]); assert (cs is None)==(old is None)
            C['compressed_seed_existence_agreements']+=1
            if cs is None: assert not actual; continue
            R=case(n,g,ss,t,D); out=set()
            for sc,order in R:
                w,signs=B.build(n,g,ss,D,cs,sc,order)
                co=tuple(qs[j] for j in order); assert B.max_clique_order(w)==co
                out.add((signs,co)); C['compact_physical_mixed_graph_witnesses']+=1
            assert out==actual
            C['complete_physical_oracle_agreements']+=1


def random_small():
    rng=random.Random(301521); trees=(('P',(0,1,2,3)),('Q',(0,1,2,3,4)),
        ('P',(('Q',(0,1,2)),3,4)),('Q',(('P',(0,1,2)),3,4)),
        ('P',(('P',(0,1)),('Q',(2,3,4)),5)),('Q',(('P',(0,1,2)),('Q',(3,4,5)),6)),
        ('P',(0,('Q',(1,('P',(2,3)),4)),5)))
    for t in trees:
        O=B.tree_orders(t); k=len(O[0]); good=[]
        for j in range(1,k+1):
            for L in combinations(range(k),j):
                S=frozenset(L)
                if all(max(o.index(v) for v in S)-min(o.index(v) for v in S)+1==len(S) for o in O): good.append(S)
        for z in range(35):
            ss=tuple(frozenset((i,)) for i in range(k))+tuple(rng.choice(good) for _ in range(1+rng.randrange(3)))
            n=len(ss); o=rng.choice(O); span=intervals(ss,o); keys=[]
            for u,(l,r) in enumerate(span):
                keys.extend([((l,0,rng.randrange(1<<20),u),(u,0)),((r,1,rng.randrange(1<<20),u),(u,1))])
            w=tuple(z for _,z in sorted(keys)); s=tuple(rng.choice((1,-1)) for _ in range(n)); g=B.geom(n,w,s)
            if z%2: g=tuple(rng.choice((1,2,3)) if a else 0 for a in g)
            D=B.comp_data(n,g,ss); R=case(n,g,ss,t,D); _,_,o0=tree_info(t); compressed_patterns(n,g,ss,D,o0)
            if z%2==0:
                sc=tuple(s[L[0]] for L in D[0]); assert (sc,o) in R
                sd=[]
                for i,L in enumerate(D[0]):
                    q=tuple((u,e) for u,e in w if u in L)
                    if sc[i]<0: q=tuple((u,1-e) for u,e in reversed(q))
                    sd.append(q)
                for a,b in list(sorted(R))[:12]: B.build(n,g,ss,D,sd,a,b)
            C['random_small_PQ_cases']+=1


def deep():
    rng=random.Random(301522)
    for height in (4,8,16,24,32):
        t=0; leaf=1
        for j in range(height):
            if j%2==0: t=('P',(t,leaf)); leaf+=1
            else: t=('Q',(t,leaf,leaf+1)); leaf+=2
        nodes,loc,o=tree_info(t); good=list(dict.fromkeys(B.leaves(u) for u in nodes.values()))
        for p,u in nodes.items():
            if isinstance(u,int) or u[0]!='Q':continue
            for i in range(len(u[1])):
                for j in range(i+1,len(u[1])): good.append(frozenset().union(*(B.leaves(z) for z in u[1][i:j+1])))
        for case_id in range(8):
            ss=tuple(frozenset((i,)) for i in range(leaf))+tuple(good)+tuple(rng.choice(good) for _ in range(5))
            n=len(ss); span=intervals(ss,o); ords=[]
            # Shared left endpoints ordered by increasing support size force
            # multiple true nested proper-overlap arcs along long prefixes.
            for u,(a,b) in enumerate(span):
                ords.extend([((a,0,len(ss[u]),u),(u,0)),((b,1,len(ss[u]),u),(u,1))])
            w=tuple(q for _,q in sorted(ords)); s=(1,)*n; g=B.geom(n,w,s)
            if case_id%2:
                G=list(g); m=[j for j,t0 in enumerate(G) if t0]
                for _ in range(3): G[rng.choice(m)]=rng.choice((1,2,3))
                g=tuple(G)
            D=B.comp_data(n,g,ss); case(n,g,ss,t,D,False); compressed_patterns(n,g,ss,D,o)
            C['deep_nonexpanded_PQ_cases']+=1

def explicit_interior():
    t=('P',(('Q',(0,1,2,3)),4)); ss=tuple(frozenset((i,)) for i in range(5))+(frozenset((1,2)),frozenset(range(5)))
    n=len(ss); g=tuple(2 if (u,v)==(5,6) else 1 if ss[u]&ss[v] else 0 for u,v in B.pairs(n))
    D=B.comp_data(n,g,ss)
    assert case(n,g,ss,t,D)==set()
    assert C['bottom_Q_interior_rejects']>0
    C['explicit_bottom_Q_interior_cases']+=1

if __name__=='__main__':
    exhaustive(); random_small(); deep(); explicit_interior()
    C.update({f'baseline_{k}':v for k,v in B.C.items()})
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
