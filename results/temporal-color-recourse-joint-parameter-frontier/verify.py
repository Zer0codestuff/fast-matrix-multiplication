from itertools import product,combinations
from collections import Counter,defaultdict
import json,random
rgen=random.Random(301707)
counts=Counter()
INF=10**8
def ck(ok,key):
    assert ok,key
    counts[key]+=1
def edge(a,b):
    assert a!=b
    return tuple(sorted((a,b)))
def mask(n,b):
    return tuple((b>>i)&1 for i in range(n))
def proper(c,es):
    return all(c[u]!=c[v] for u,v in es)
def hdist(a,b):return sum(x!=y for x,y in zip(a,b))
def uncut(es,z):return sum(z[u]==z[v] for u,v in es)
def cost(seq):return sum(hdist(a,b) for a,b in zip(seq,seq[1:]))
def direct_opt(n,layers):
    states=list(range(1<<n))
    old={b:0 for b in states if proper(mask(n,b),layers[0])}
    for l in layers[1:]:
        old={b:min(v+(a^b).bit_count() for a,v in old.items()) for b in states if proper(mask(n,b),l)}
    return min(old.values())
def allmatch(n,es):
    return [l for k in range(n//2+1) for l in combinations(es,k) if len({v for e in l for v in e})==2*k]

def interval_ports(n,layers):
    edges=sorted({e for l in layers for e in l})
    hard=[];per=[[] for _ in range(n)];spanned={}
    for u,v in edges:
        t=0
        while t<len(layers):
            if (u,v) not in layers[t]:
                t+=1;continue
            s=t
            while t<len(layers) and (u,v) in layers[t]:t+=1
            a=2*len(hard);b=a+1;hard.append((a,b))
            per[u].append((s,t,a));per[v].append((s,t,b))
            spanned[a]=(u,s,t);spanned[b]=(v,s,t)
    soft=[]
    for v,lst in enumerate(per):
        lst.sort()
        for a,b in zip(lst,lst[1:]):
            ck(a[1]<=b[0],'disjoint_incident_intervals')
            soft.append(edge(a[2],b[2]))
    return hard,soft,per,spanned

def event_value(hard,soft,z):
    if not proper(z,hard):return INF
    return sum(z[a]!=z[b] for a,b in soft)
def event_lift(n,per,z,T,layers):
    seq=[]
    pos=[0]*n
    current=[z[ll[0][2]] if ll else 0 for ll in per]
    for t in range(T):
        for v in range(n):
            if pos[v]<len(per[v]) and per[v][pos[v]][0]==t:
                current[v]=z[per[v][pos[v]][2]];pos[v]+=1
        seq.append(tuple(current))
        ck(proper(current,layers[t]),'interval_actual_lift_proper')
    return seq

def check_decomp(bags,parent,edges):
    holder=defaultdict(list)
    for i,b in enumerate(bags):
        for v in b:holder[v].append(i)
    for a,b in edges:
        ck(bool(set(holder[a])&set(holder[b])),'supplied_bag_edge_cover')
    for v,keep in holder.items():
        # A rooted tree's induced set is connected iff exactly one node
        # of the set has a parent outside it.
        s=set(keep)
        ck(sum(parent[i] not in s for i in keep)==1,'supplied_bag_running_intersection')

def tree_dp(n,hard,soft,per,bags,parent):
    lifted=[tuple(sorted(a[2] for v in b for a in per[v])) for b in bags]
    check_decomp(lifted,parent,hard+soft)
    max_old=max(map(len,bags))
    max_port=max(map(len,per))
    ck(max(map(len,lifted))<=max_old*max_port,'lifted_width_bound')
    owns=[[] for _ in bags]
    for e,required in [(e,True) for e in hard]+[(e,False) for e in soft]:
        b=next(i for i,bb in enumerate(lifted) if set(e)<=set(bb));owns[b].append((e,required))
    children=[[] for _ in parent]
    for j,p in enumerate(parent):
        if p>=0:children[p].append(j)
    vals={}
    def solve(b):
        for child in children[b]:solve(child)
        tab={}
        keys=lifted[b]
        sub=[]
        for child in children[b]:
            intr=tuple(x for x in keys if x in lifted[child])
            old=vals[child]
            projection={}
            for z,c in old.items():
                k=tuple(z[lifted[child].index(x)] for x in intr)
                projection[k]=min(projection.get(k,INF),c)
            sub.append((tuple(keys.index(x) for x in intr),projection))
        positions={v:i for i,v in enumerate(keys)}
        for z in product(range(2),repeat=len(keys)):
            w=0
            for (u,v),required in owns[b]:
                if required:
                    if z[positions[u]]==z[positions[v]]:w=INF;break
                else:w+=z[positions[u]]!=z[positions[v]]
            if w<INF:
                for intr,dic in sub:w+=dic.get(tuple(z[i] for i in intr),INF)
            tab[z]=min(w,INF)
            counts['literal_lifted_table_cells']+=1
        vals[b]=tab
    rt=parent.index(-1);solve(rt)
    return min(vals[rt].values())

# Actual finite matching snapshots with repeated consecutive intervals and
# supplied nontrivial width-two decompositions.
for n,es,bags,parent in [
    (3,((0,1),(0,2),(1,2)),[(0,1,2)],[-1]),
    (4,((0,1),(0,2),(1,2),(2,3)),[(0,1,2),(2,3)],[-1,0]),
    (5,((0,1),(0,2),(1,2),(0,3),(0,4),(3,4)),[(0,1,2),(0,3,4)],[-1,0])]:
    ms=allmatch(n,es)
    layerlists=list(product(ms,repeat=3))
    if n==5:layerlists=layerlists[:400]+[tuple(rgen.choice(ms) for _ in range(4)) for i in range(80)]
    for layers in layerlists:
        hard,soft,per,spanned=interval_ports(n,layers)
        dp=direct_opt(n,layers)
        ck(dp==tree_dp(n,hard,soft,per,bags,parent),'exact_lifted_dp_physical')
        if len(hard)<=6:
            best=INF
            for b in range(1<<len(hard)):
                z=tuple(x for j in range(len(hard)) for x in (((b>>j)&1),1-((b>>j)&1)))
                val=event_value(hard,soft,z)
                best=min(best,val)
                if b<3:
                    seq=event_lift(n,per,z,len(layers),layers)
                    ck(val==cost(seq),'interval_lift_cost_exact')
            ck(best==dp,'event_direct_optimum')
        cseq=[]
        for l in layers:
            c=list(mask(n,rgen.randrange(1<<n)))
            for a,b in l:c[b]=1-c[a]
            cseq.append(c)
        ports=[None]*len(spanned)
        for i,(v,s,t) in spanned.items():ports[i]=cseq[s][v]
        ck(event_value(hard,soft,ports)<=cost(cseq),'arbitrary_temporal_event_lower')

def build(n,H):
    phases=[]
    bridgepairs=[]
    for i in range(n):
        if i:
            p=len(phases);q=p+1;phases.extend((('p',i),('q',i)))
            bridgepairs.append((p,q))
        phases.append(('v',i))
    sourcepairs=[edge(phases.index(('v',u)),phases.index(('v',v))) for u,v in H]
    allpairs=sourcepairs+bridgepairs
    M=len(allpairs)
    # Construct balanced tree with exact M leaves; subdivide odd-depth leaf edge.
    relay_edges=[];leaves=[];parity={};lev={}
    bags=[];par=[]
    N=0
    def vertex(depth):
        nonlocal N
        v=N;N+=1;parity[v]=depth%2;lev[v]=depth;return v
    def make(v,num,depth,inbag):
        if num==1:
            if depth%2:
                u=vertex(depth+1)
                relay_edges.append(edge(v,u));bags.append((v,u));par.append(inbag);leaves.append((u,len(bags)-1))
            else:leaves.append((v,inbag))
            return
        for cnt in (num//2,num-num//2):
            u=vertex(depth+1);relay_edges.append(edge(v,u))
            bags.append((v,u));par.append(inbag);make(u,cnt,depth+1,len(bags)-1)
    root=vertex(0);bags.append((root,));par.append(-1)
    make(root,M,0,0)
    R=N;B=R*(n-1)+1
    banks=[];base=[];spokes=[[] for _ in phases];tree_edges=list(relay_edges)
    pairs=[]
    for j,((i,k),(hub,hbag)) in enumerate(zip(allpairs,leaves)):
        S=B if j<len(sourcepairs) else R
        terminals=[N,N+1];N+=2
        a,b=terminals
        base.append(edge(a,b))
        spokes[i].append(edge(hub,a));spokes[k].append(edge(hub,b))
        bags.append((hub,a,b));par.append(hbag);tri_idx=len(bags)-1
        pairbanks=[]
        for term in terminals:
            vv=[term]+list(range(N,N+S-1));N+=S-1
            bankpar={term:0};bbags={term:tri_idx}
            for h in range(1,S):
                # Terminal has only one bank child; remaining binary heap.
                parent_idx=0 if h==1 else h//2
                u,v=vv[parent_idx],vv[h]
                bankpar[v]=1-bankpar[u]
                tree_edges.append(edge(u,v))
                bags.append((u,v));par.append(bbags[u]);bbags[v]=len(bags)-1
            pairbanks.append((vv,bankpar))
        ck(parity[hub]==0,'relay_hub_even')
        pairs.append((i,k,S,pairbanks))
    all_es=tree_edges+base+sum(spokes,[])
    ck(len(set(all_es))==len(all_es),'aggregate_simple')
    deg=Counter(v for e in all_es for v in e)
    ck(max(deg.values())<=3 and len(deg)==N,'aggregate_subcubic_connected_vertices')
    check_decomp(bags,par,all_es)
    ck(max(map(len,bags))==3,'aggregate_literal_width_two')
    stages=[tuple(tree_edges+base)]+[tuple(tree_edges+l) for l in spokes]
    return N,R,B,phases,sourcepairs,bridgepairs,parity,pairs,tree_edges,base,spokes,stages

def color_markers(I,z,arbitrary=False):
    N,R,B,phases,sourcepairs,bridgepairs,parity,pairs,tree_edges,base,spokes,stages=I
    cols=[]
    bits=[(1-z[i],z[i]) for i,k,S,p in pairs]
    for t in range(len(phases)+1):
        col=[None]*N
        root_bit=z[max(0,t-1)]
        for v,p in parity.items():col[v]=p^root_bit
        for j,(i,k,S,pairbanks) in enumerate(pairs):
            a,b=bits[j]
            if arbitrary:
                if t==0:
                    a=rgen.randrange(2);b=1-a
                else:
                    a=1-z[i] if t-1==i else rgen.randrange(2)
                    b=1-z[k] if t-1==k else rgen.randrange(2)
            else:
                if t-1>=k:b=1-z[k]
            for label,(vv,bankpar) in zip((a,b),pairbanks):
                for v in vv:col[v]=label^bankpar[v]
        ck(None not in col and proper(col,stages[t]),'full_phase_coloring_proper')
        cols.append(tuple(col))
    return cols
def E(I,z):
    N,R,B,phases,sourcepairs,bridgepairs,*_=I
    return B*sum(z[i]==z[j] for i,j in sourcepairs)+R*sum(z[i]==z[j] for i,j in bridgepairs)+R*sum(a!=b for a,b in zip(z,z[1:]))
def exact_lift(I,f):
    phases=I[3]
    return tuple(f[i] if t=='v' else f[i-1] if t=='p' else f[i] for t,i in phases)

def once_updates(I,cols):
    N,R,B,phases,sourcepairs,bridgepairs,parity,pairs,trees,base,spokes,stages=I
    active=set();seen=set();degs=Counter();current=cols[0];C=0
    def add(e):
        a,b=e;ck(e not in seen and e not in active,'once_unique_activation')
        seen.add(e);active.add(e);degs[a]+=1;degs[b]+=1
        ck(max(degs[a],degs[b])<=3,'once_snapshot_degree')
        ck(current[a]!=current[b],'once_actual_add_proper')
    def rem(e):
        a,b=e;ck(e in active,'once_actual_delete')
        active.remove(e);degs[a]-=1;degs[b]-=1
    for e in trees+base:add(e)
    for e in base:rem(e)
    for i,l in enumerate(spokes):
        target=cols[i+1];C+=hdist(current,target);current=target
        ck(proper(current,active),'once_flip_persistent_forest')
        for e in l:add(e)
        ck(proper(current,active),'once_complete_marker')
        for e in l:rem(e)
    for e in trees:rem(e)
    ck(not active and len(seen)==len(trees)+len(base)+sum(map(len,spokes)),'once_start_end_empty')
    ck(C==cost(cols),'once_actual_hamming')

def singleton_updates(I,cols):
    N,R,B,phases,sourcepairs,bridgepairs,parity,pairs,trees,base,spokes,stages=I
    Q0=B*len(sourcepairs)+R*len(bridgepairs);L=Q0+1
    active=None;C=0;seen=Counter();prev=cols[0]
    for t,l in enumerate(stages):
        current=cols[t];C+=hdist(current,prev);prev=current
        for rep in range(L):
            ck(active is None,'repeated_round_empty')
            for e in l:
                ck(active is None,'repeated_singleton_add')
                active=e;seen[e]+=1
                ck(current[e[0]]!=current[e[1]],'repeated_literal_proper')
                ck(active==e,'repeated_singleton_delete')
                active=None
    ck(active is None and C==cost(cols),'repeated_actual_hamming')
    ck(all(v>=L for v in seen.values()),'actual_reactivation_count')
    # Nonzero integer costs cannot hit every one of L disjoint marker blocks.
    counts['literal_repeated_edge_events']+=sum(seen.values())

for n in range(2,5):
    es=list(combinations(range(n),2))
    for ww in range(1,1<<len(es)):
        H=tuple(e for j,e in enumerate(es) if ww>>j&1)
        if len({v for e in H for v in e})<n:continue
        I=build(n,H)
        N,R,B,phases,sourcepairs,bridgepairs,*_=I
        vals=[]
        for bits in range(1<<n):
            f=mask(n,bits);z=exact_lift(I,f);cols=color_markers(I,z)
            val=B*uncut(H,f)+R*(n-1)
            ck(cost(cols)==E(I,z)==val,'exact_affine_source_lift')
            vals.append(val)
            if bits in (0,1):once_updates(I,cols)
            if n==2 or (n==3 and len(H)==3 and bits==1):singleton_updates(I,cols)
        ck(min(vals)==B*min(uncut(H,mask(n,b)) for b in range(1<<n))+R*(n-1),'affine_minimum')
        if n<=3:zs=range(1<<len(phases))
        else:zs=[rgen.randrange(1<<len(phases)) for _ in range(30)]
        for bits in zs:
            z=mask(len(phases),bits)
            cols=color_markers(I,z)
            ck(cost(cols)==E(I,z),'marker_exact_arbitrary_root_bits')
            f=tuple(z[phases.index(('v',v))] for v in range(n))
            ck(B*uncut(H,f)<=cost(cols)-R*(n-1),'marker_source_extraction')
            arbitrary=color_markers(I,z,True)
            ck(cost(arbitrary)>=E(I,z),'arbitrary_full_marker_debit')
for L in range(1,17):
    for bits in range(1<<min(L,10)):
        blocks=mask(L,bits)
        if sum(blocks)<L:ck(0 in blocks,'clean_marker_integer_debit')
print(json.dumps({'checks':dict(sorted(counts.items())),'total':sum(counts.values()),'verification':'PASS'},sort_keys=True,indent=2))
