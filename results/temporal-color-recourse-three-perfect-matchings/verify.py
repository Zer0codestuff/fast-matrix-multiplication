from itertools import combinations, product
from collections import Counter
import json, random

counts=Counter()
rng=random.Random(301643)
def ck(ok,name):
    assert ok,name
    counts[name]+=1
def edge(a,b):
    assert a!=b
    return tuple(sorted((a,b)))
def mask(n,word):
    return tuple((word>>i)&1 for i in range(n))
def proper(col,es):
    return all(col[a]!=col[b] for a,b in es)
def hdist(a,b):
    return sum(x!=y for x,y in zip(a,b))
def cost(seq):
    return sum(hdist(a,b) for a,b in zip(seq,seq[1:]))
def uncut(es,z):
    return sum(z[a]==z[b] for a,b in es)
def match(n,es):
    return len(set(es))==len(es) and len({u for e in es for u in e})==2*len(es) and all(0<=u<n for e in es for u in e)

def grid_instance(n,es):
    incident=[[] for _ in range(n)]
    for a,b in es:
        incident[a].append(b)
        incident[b].append(a)
    cells=[]
    owner=[]
    idx={}
    ports={}
    E=[]; M=[]; L=[]; eq=[]
    for v in range(n):
        d=len(incident[v])
        bank=[]
        for i in range(d):
            row=[]
            for j in range(d):
                c=len(owner)
                owner.append(v); idx[v,i,j]=c; row.append(c)
                M.append(edge(2*c,2*c+1))
            bank.append(row)
        cells.append(bank)
        for i,u in enumerate(incident[v]):
            ports[v,u]=idx[v,i,0]
        for i in range(d):
            for j in range(d):
                c=idx[v,i,j]
                if j+1<d:
                    b=idx[v,i,j+1]; E.append(edge(2*c+1,2*b));eq.append(edge(c,b))
                if i+1<d:
                    b=idx[v,i+1,j]; L.append(edge(2*c+1,2*b));eq.append(edge(c,b))
    ports_es=[edge(ports[a,b],ports[b,a]) for a,b in es]
    E.extend(edge(2*a,2*b) for a,b in ports_es)
    N=2*len(owner)
    layers=(tuple(E),tuple(M),tuple(L))
    ck(all(match(N,l) for l in layers),'grid_matching')
    ck(len(set(E+M+L))==sum(map(len,layers)),'grid_disjoint')
    return N,layers,cells,owner,eq,ports_es

def middle(z):
    return tuple(b for a in z for b in (a,1-a))
def repair(col,es):
    c=list(col)
    for a,b in es:
        if c[a]==c[b]: c[b]^=1
    return tuple(c)

def choose_outer(layers,N,mid):
    seq=[repair(mid,layers[0]),mid,repair(mid,layers[2])]
    for y,l in zip(seq,layers):
        ck(proper(y,l),'physical_proper')
    return tuple(seq)

def round_grid(z,cells,eq,ports_es):
    labels=[]; totalminor=0
    for bank in cells:
        d=len(bank)
        if not d:
            labels.append(0); continue
        maj=int(sum(z[row[0]] for row in bank)>d/2)
        labels.append(maj)
        minority=[i for i in range(d) if z[bank[i][0]]!=maj]
        major=[i for i in range(d) if z[bank[i][0]]==maj]
        seen=set()
        for j,(i,h) in enumerate(zip(minority,major)):
            direction=1 if h>i else -1
            path=bank[i][:j+1]+[bank[t][j] for t in range(i+direction,h+direction,direction)]+bank[h][:j][::-1]
            pe={edge(a,b) for a,b in zip(path,path[1:])}
            ck(len(pe)==len(path)-1 and not (seen&pe),'grid_edge_disjoint_path')
            ck(all(p in eq for p in pe),'grid_path_literal_edges')
            ck(z[path[0]]!=z[path[-1]] and any(z[a]!=z[b] for a,b in pe),'grid_path_disagreement')
            seen.update(pe)
        totalminor+=len(minority)
    W=sum(z[a]!=z[b] for a,b in eq)+uncut(ports_es,z)
    ck(totalminor<=sum(z[a]!=z[b] for a,b in eq),'grid_minority_debit')
    return tuple(labels),W

def events(n,layers,seq):
    evt=[[] for _ in range(n)]
    for t,(l,col) in enumerate(zip(layers,seq)):
        for a,b in l:
            ck(col[a]!=col[b],'event_proper')
            evt[a].append((t,col[a]));evt[b].append((t,col[b]))
    return evt
def intrinsic(evt):
    return sum(a[1]!=b[1] for l in evt for a,b in zip(l,l[1:]))
def canonical(n,layers,evt):
    seq=[]
    pos=[0]*n
    current=[e[0][1] if e else 0 for e in evt]
    for t,l in enumerate(layers):
        for v in range(n):
            if pos[v]<len(evt[v]) and evt[v][pos[v]][0]==t:
                current[v]=evt[v][pos[v]][1];pos[v]+=1
        seq.append(tuple(current))
        ck(proper(current,l),'canonical_proper')
    ck(cost(seq)==intrinsic(evt),'canonical_event_cost')
    return tuple(seq)
def serialize(n,layers,seq):
    flat=[()]
    es=[[] for _ in range(n)]
    for l,col in zip(layers,seq):
        for a,b in l:
            t=len(flat)
            flat.extend(((a,b),()))
            flat[-2]=((a,b),)
            es[a].append((t,col[a]));es[b].append((t,col[b]))
    out=canonical(n,flat,es)
    ck(cost(out)==intrinsic(events(n,layers,seq)),'serialized_actual_cost')
    return flat,out

def complete(N,layers):
    out=[]
    for t,l in enumerate(layers):
        cur=[edge(a+c*N,b+c*N) for c in range(4) for a,b in l]
        free=set(range(N))-{x for e in l for x in e}
        for v in sorted(free):
            for i in range(2):
                j=i if t==0 else 1-i
                cur.append(edge(v+i*N,v+(2+j)*N))
        ck(match(4*N,cur) and len(cur)*2==4*N,'perfect_layer')
        out.append(tuple(cur))
    ck(len(set(sum((list(l) for l in out),[])))==sum(map(len,out)),'perfect_disjoint')
    deg=Counter(v for l in out for e in l for v in e)
    ck(all(deg[v]==3 for v in range(4*N)),'perfect_cubic')
    return tuple(out)
def even_palette(N,layers,seq,s):
    expanded=[]; colors=[]
    for l,col in zip(layers,seq):
        ll=[edge(v*s+a,v*s+b) for v in range(N) for a,b in combinations(range(s),2)]
        ll.extend(edge(u*s+a,v*s+b) for u,v in l for a in range(s) for b in range(s))
        cc=tuple(col[u]*s+a for u in range(N) for a in range(s))
        ck(proper(cc,ll),'even_palette_lift')
        expanded.append(ll); colors.append(cc)
    ck(cost(colors)==s*cost(seq),'even_palette_lift_cost')
    arbitrary=[]
    for l in layers:
        cc=[None]*(N*s)
        for u,v in l:
            permutation=list(range(2*s));rng.shuffle(permutation)
            cc[u*s:(u+1)*s]=permutation[:s];cc[v*s:(v+1)*s]=permutation[s:]
        for v in range(N):
            if cc[v*s] is None: cc[v*s:(v+1)*s]=rng.sample(range(2*s),s)
        arbitrary.append(tuple(cc))
        ck(proper(cc,expanded[len(arbitrary)-1]),'even_palette_arbitrary')
    mem=[]
    for label in range(2*s):
        binary=tuple(tuple(int(label in c[u*s:(u+1)*s]) for u in range(N)) for c in arbitrary)
        ck(all(proper(c,l) for c,l in zip(binary,layers)),'even_palette_member_proper')
        mem.append(cost(binary))
    ck(sum(mem)<=2*cost(arbitrary),'even_palette_membership_debit')
    ck(s*min(mem)<=cost(arbitrary),'even_palette_best_member')


for n in range(2,7):
    pairs=list(combinations(range(n),2))
    words=range(1,1<<len(pairs)) if n<=4 else [rng.randrange(1,1<<len(pairs)) for _ in range(24)]
    for word in words:
        es=tuple(e for j,e in enumerate(pairs) if word>>j&1)
        N,layers,cells,owner,eq,ports_es=grid_instance(n,es)
        for bits in range(1<<n):
            v=mask(n,bits)
            z=tuple(v[a] for a in owner)
            seq=choose_outer(layers,N,middle(z))
            ck(cost(seq)==uncut(es,v),'cut_lift_exact')
        if N<=24:
            zs=range(1<<(N//2))
        else:
            zs=[rng.randrange(1<<(N//2)) for _ in range(60)]
        best_grid=10**9
        for wordz in zs:
            z=mask(N//2,wordz)
            lab,W=round_grid(z,cells,eq,ports_es)
            ck(uncut(es,lab)<=W,'grid_reconstruct_exact')
            seq=choose_outer(layers,N,middle(z))
            ck(cost(seq)==W,'grid_outer_exact')
            best_grid=min(best_grid,W)
        if N<=24:
            ck(best_grid==min(uncut(es,mask(n,b)) for b in range(1<<n)),'grid_exhaustive_optimum')
        z=mask(N//2,rng.randrange(1<<(N//2)))
        seq=choose_outer(layers,N,middle(z))
        # Arbitrary physically proper outer colors with the same middle.
        arbitrary=[]
        for l in (layers[0],layers[2]):
            a=list(mask(N,rng.randrange(1<<N)))
            for u,v in l: a[v]=1-a[u]
            arbitrary.append(tuple(a))
        arbitrary=(arbitrary[0],middle(z),arbitrary[1])
        lab,W=round_grid(z,cells,eq,ports_es)
        ck(cost(arbitrary)>=W>=uncut(es,lab),'arbitrary_temporal_lower')
        perfect=complete(N,layers)
        four=tuple(c+c+tuple(1-b for b in c)*2 for c in seq)
        ck(all(proper(c,l) for c,l in zip(four,perfect)),'perfect_actual_witness')
        ck(cost(four)==4*cost(seq),'perfect_cost')
        serialize(4*N,perfect,four)
        for s in (1,2,3):
            even_palette(4*N,perfect,four,s)

def all_matchings(n):
    pairs=list(combinations(range(n),2))
    return [es for j in range(n//2+1) for es in combinations(pairs,j) if match(n,es)]
def direct_opt(n,layers):
    states=list(product(range(2),repeat=n))
    val={c:0 for c in states if proper(c,layers[0])}
    for l in layers[1:]:
        val={c:min(v+hdist(c,b) for b,v in val.items()) for c in states if proper(c,l)}
    return min(val.values())

def event_opt(n,layers):
    occ=[(t,a,b) for t,l in enumerate(layers) for a,b in l]
    paths=[]; per=[[] for _ in range(n)]
    for i,(t,a,b) in enumerate(occ):
        per[a].append((i,0));per[b].append((i,1))
    for lst in per:
        for (i,s),(j,r) in zip(lst,lst[1:]):
            paths.append((i,j,s^r))
    best=10**9
    for bits in range(1<<len(occ)):
        z=mask(len(occ),bits)
        vv=sum((z[i]^z[j]^p)!=0 for i,j,p in paths)
        v2=0
        for i,j,p in paths:
            # even path if equal penalty, odd path if unequal penalty
            length=3 if p else 2
            val=min(uncut(tuple((a,a+1) for a in range(length)),(z[i],)+a+(z[j],))
                    for a in product(range(2),repeat=length-1))
            ck(val==int((z[i]^z[j]^p)!=0),'literal_simple_path_penalty')
            v2+=val
        ck(vv==v2,'event_simple_graph_objective')
        best=min(best,vv)
    return best
for n in range(1,5):
    ms=all_matchings(n)
    for a,b in product(ms,repeat=2):
        ck(direct_opt(n,(a,b))==0,'two_snapshot_zero')
    for layers in product(ms,repeat=3):
        v=direct_opt(n,layers)
        ck(v==event_opt(n,layers),'full_event_dp_agreement')
        flat=[()]
        for l in layers:
            for a,b in l: flat.extend((((a,b),),()))
        ck(v==direct_opt(n,flat),'full_serialized_dp_agreement')

# Literal private-clique synchronization: every edge has one activation
# interval; actual sparse witness colors start fixed, with only probe flips.
def sync_fixture(k,n,es,labels):
    m=len(es);R=2*m+1;Q=(m+1)*R;B=Q+m+1
    banks=n+k-2
    # terminals 0...banks*B-1, fresh private vertices allocated incrementally
    colors=[]
    for b in range(banks):
        c=labels[b] if b<n else b-n+2
        colors.extend([c]*B)
    active=set();seen=set();degs=Counter()
    changes=0
    def add(a,b):
        e=edge(a,b)
        ck(e not in seen and e not in active,'sync_unique_activation')
        seen.add(e);active.add(e)
        degs[a]+=1;degs[b]+=1
        ck(degs[a]<k and degs[b]<k,'sync_degree_bound')
        ck(colors[a]!=colors[b],'sync_actual_proper_insert')
    def rem(a,b):
        e=edge(a,b)
        ck(e in active,'sync_actual_delete')
        active.remove(e);degs[a]-=1;degs[b]-=1
    def clique(vs):
        for a,b in combinations(vs,2): add(a,b)
        ck(all(colors[a]!=colors[b] for a,b in combinations(vs,2)),'sync_full_clique')
    def declique(vs):
        for a,b in combinations(vs,2): rem(a,b)
        ck(not active,'sync_empty_boundary')
    def terminal(b,j):return b*B+j
    q=0
    for gap in range(m+1):
        for rr in range(R):
            q+=1
            for b in range(banks):
                t0=terminal(b,0)
                c=colors[t0]
                for j in range(1,B):
                    tj=terminal(b,j)
                    private=list(range(len(colors),len(colors)+k-1))
                    colors.extend(a for a in range(k) if a!=c)
                    clique(private+[t0])
                    for u in private: rem(t0,u)
                    for u in private: add(tj,u)
                    ck(colors[tj]==colors[t0],'sync_equal_terminal')
                    declique(private+[tj])
            anchors=[terminal(b,q) for b in range(n,banks)]
            clique(anchors);declique(anchors)
            for v in range(n):
                for a in anchors:
                    add(terminal(v,q),a);rem(terminal(v,q),a)
            ck(not active,'sync_round_boundary')
        if gap<m:
            u,v=es[gap];i=Q+gap+1
            x,y=terminal(u,i),terminal(v,i)
            bad=colors[x]==colors[y]
            if bad: colors[y]^=1;changes+=1
            clique([x,y]+[terminal(b,i) for b in range(n,banks)])
            declique([x,y]+[terminal(b,i) for b in range(n,banks)])
            if bad: colors[y]^=1;changes+=1
    ck(q==Q and not active,'sync_all_rounds')
    ck(changes==2*uncut(es,labels),'sync_physical_witness_cost')
    ck(all(colors[b*B+j]==(labels[b] if b<n else b-n+2) for b in range(banks) for j in range(B)),'sync_restored_banks')
    counts['sync_literal_vertices']+=len(colors)
    counts['sync_literal_edges']+=len(seen)
for k in range(2,6):
    for n,es,labels in ((2,((0,1),),(0,0)),(2,((0,1),),(0,1)),
                       (3,((0,1),(1,2),(0,2)),(0,0,1))):
        sync_fixture(k,n,es,labels)
    # All actual colorings of the two K_k's sharing their k-1 clique.
    for y in product(range(k),repeat=k+1):
        if len(set(y[:k]))==k and len(set(y[:k-1]+y[k:]))==k:
            ck(y[k-1]==y[k],'sync_all_local_equalities')

print(json.dumps({'checks':dict(sorted(counts.items())),'total':sum(counts.values()),'verification':'PASS'},sort_keys=True,indent=2))
