import collections, itertools, json, math, random
C=collections.Counter(); rng=random.Random(2612291624)
def check(b,tag):
    assert b,tag
    C[tag]+=1
def graph(n,edges):
    A=[set() for _ in range(n)]
    for u,v in edges: A[u].add(v);A[v].add(u)
    return A
def bfs(A,s,allowed=None):
    d={s:0};p={s:None};Q=collections.deque([s])
    while Q:
        u=Q.popleft()
        for v in sorted(A[u]):
            if v not in d and (allowed is None or v in allowed):
                d[v]=d[u]+1;p[v]=u;Q.append(v)
    return d,p
def path(A,u,v):
    d,p=bfs(A,u);z=[v]
    while z[-1]!=u:z.append(p[z[-1]])
    return z[::-1]
def edges(A):return [(u,v) for u in range(len(A)) for v in sorted(A[u]) if u<v]
def ancestors(parent,i):
    out=[i]
    while parent[out[-1]] is not None:out.append(parent[out[-1]])
    return out
def maximum_width(A,order):
    pos={x:i for i,x in enumerate(order)}
    return max((abs(pos[u]-pos[v]) for u,v in edges(A)),default=0)
def terminal_tree(A,order,S):
    n=len(A);q=len(S);b=maximum_width(A,order);pos={x:i for i,x in enumerate(order)}
    marked=[0,n-1]+[pos[x] for x in S]
    coords={x:min(abs(pos[x]-j) for j in marked) for x in order}
    order=sorted(order,key=lambda x:(coords[x],x not in S,pos[x]));b1=maximum_width(A,order)
    check(set(order[:q])==set(S),'terminal_fold');check(b1<=4*(q+2)*(b+1),'fold_width')
    p=[None]*n;comps={};seen=set();index={u:i for i,u in enumerate(order)}
    # Literal prefix components and union-tree parent edges.
    for i,x in enumerate(order):
        seen.add(x);cc=set(bfs(A,x,seen)[0]);comps[i]=cc
        for j in range(i):
            if p[j] is None and order[j] in cc:p[j]=i
    for i in range(n):
        members={order[j] for j in range(n) if i in ancestors(p,j)}
        check(members==comps[i],'literal_prefix_union_subtrees')
    L=[]
    for i in range(n):
        a=next(j for j in ancestors(p,i) if comps[j]&S);L.append(frozenset(comps[a]&S))
    groups={l:[i for i in range(n) if L[i]==l] for l in set(L)}
    check(len(groups)<=2*q-1,'laminar_label_count')
    pp=[None]*n
    for l,g in groups.items():
        for a,b_ in zip(g,g[1:]):pp[a]=b_
        if g[-1]!=n-1:pp[g[-1]]=p[g[-1]]
    for i in range(n):
        check(set(ancestors(p,i))<=set(ancestors(pp,i)),'all_ancestor_paths')
        if pp[i] is not None:check(pp[i]>i,'strict_parent_index')
    Ted=[];N=n
    for i,j in enumerate(pp):
        if j is None:continue
        u=i
        for _ in range(j-i-1):Ted.append((u,N));u=N;N+=1
        Ted.append((u,j))
    T=graph(N,Ted)
    check(N<=2*q*(n-1)+1,'physical_tree_size');check(len(Ted)==N-1 and len(bfs(T,0)[0])==N,'literal_tree')
    check(sum(len(a)==1 for a in T)<=2*q,'few_leaves')
    for u,v in edges(A):
        i,j=sorted([index[u],index[v]]);check(bfs(T,i)[0][j]==j-i<=b1,'edge_telescoping')
    for u,v in itertools.combinations(sorted(S),2):
        i,j=index[u],index[v];m=next(t for t in ancestors(p,i) if t in ancestors(p,j))
        mm=next(t for t in ancestors(pp,i) if t in ancestors(pp,j))
        check(m==mm,'terminal_exact_lca');dt=bfs(T,i)[0][j]
        check(dt==2*m-i-j and bfs(A,u)[0][v]<=2*q*dt,'weighted_terminal_contraction')
    return T,index,b,b1

def metric_order(D,A):
    # Kruskal threshold-component hierarchy as literal cluster lists.
    clusters=[[a] for a in sorted(A)]
    for d in sorted({D[a][b] for a,b in itertools.combinations(A,2)}):
        old=list(clusters);G=graph(len(old),[(i,j) for i in range(len(old)) for j in range(i+1,len(old)) if any(D[u][v]<=d for u in old[i] for v in old[j])])
        unused=set(range(len(old)));clusters=[]
        while unused:
            ids=sorted(bfs(G,min(unused))[0]);unused.difference_update(ids);clusters.append([v for i in ids for v in old[i]])
    assert len(clusters)==1
    order=clusters[0];f={order[0]:0}
    for a,b in zip(order,order[1:]):f[b]=f[a]+D[a][b]
    for a,b in itertools.combinations(A,2):check(D[a][b]<=abs(f[a]-f[b])<=len(A)**2*D[a][b],'skeleton_metric_pairs')
    return f

def segment(L,x,y):
    if x>y:return segment(L,y,x)[::-1]
    g=y-x
    if g>=L:return [x+g*j//L for j in range(L+1)]
    z=(L-g)//2;v=list(range(x,x-z-1,-1))+list(range(x-z+1,y+1))
    if len(v)<L+1:v.append(y)
    assert len(v)==L+1
    return v

def tree_line(T,S):
    A=sorted(set(S)|{u for u in range(len(T)) if len(T[u])!=2});D={u:bfs(T,u)[0] for u in A};f=metric_order(D,A);maxstep=len(A)**2
    for u in A:
        for v in sorted(T[u]):
            seq=[u,v]
            while seq[-1] not in f: # other skeleton vertices only: f is later filled with interiors
                choices=T[seq[-1]]-{seq[-2]}
                if len(choices)!=1:break
                seq.append(next(iter(choices)))
            if seq[-1] not in A:continue
            if seq[0]>seq[-1]:continue
            coords=segment(len(seq)-1,f[seq[0]],f[seq[-1]])
            check(max(collections.Counter(coords).values())<=3,'literal_segment_congestion')
            for x,y in zip(seq,coords):
                if x in f:check(f[x]==y,'segment_agreement')
                f[x]=y
    # The above skip of already filled interiors is intentional when visiting from the reverse end.
    check(len(f)==len(T),'complete_subdivided_line')
    for u,v in edges(T):check(abs(f[u]-f[v])<=maxstep,'literal_expanded_line_edges')
    check(max(collections.Counter(f.values()).values())<=3*len(A),'line_congestion')
    check(max(f.values())-min(f.values())+1<=maxstep*len(T)+1,'line_span')
    return f

def cyclic_order(H,b):
    out=[]
    def go(u,p,depth):
        if depth%2==0:out.append(u)
        for v in sorted(H[u]):
            if v not in seen:seen.add(v);go(v,u,depth+1)
        if depth%2:out.append(u)
    seen={b};go(b,None,0)
    check(len(out)==len(H) and len(set(out))==len(H) and out[0]==b,'literal_dfs_cyclic_order')
    for u,v in zip(out,out[1:]+out[:1]):check(bfs(H,u)[0][v]<=3,'literal_dfs_cycle_gap')
    return out

def host_path(M,H,a,b):
    N=len(H)
    if M==0:
        assert a==b;return [a]
    if N==1:return [0]*(M+1)
    P=path(H,a,b);d=len(P)-1
    if d>=M:Q=[P[d*j//M] for j in range(M+1)]
    else:
        Q=P[:];extra=M-d;order=cyclic_order(H,b)
        while extra>=N:Q+=order[1:]+[b];extra-=N
        half=extra//2;Q+=order[1:half+1]+order[:half][::-1]
        if extra%2:Q.append(b)
    check(len(Q)==M+1 and Q[0]==a and Q[-1]==b,'literal_fixed_endpoints')
    for u,v in zip(Q,Q[1:]):check(bfs(H,u)[0][v]<=max(3,(d+M-1)//M),'literal_host_path_steps')
    check(max(collections.Counter(Q).values())<=5+M//N,'host_path_congestion')
    return Q

def run(A,order,S,H,h):
    n=len(A);q=len(S);N=len(H);T,idx,b,b1=terminal_tree(A,order,S);f=tree_line(T,{idx[x] for x in S});g={u:f[idx[u]] for u in range(n)}
    for u,v in edges(A):check(abs(g[u]-g[v])<=25*q*q*b1,'source_line_edge_stretch')
    for u,v in itertools.combinations(sorted(S),2):check(bfs(A,u)[0][v]<=2*q*abs(g[u]-g[v]),'source_line_terminal_contraction')
    Sord=sorted(S,key=lambda x:g[x]);lo=min(g.values());hi=max(g.values());centers=[lo]+[g[x] for x in Sord]+[hi];targets=[h[Sord[0]]]+[h[x] for x in Sord]+[h[Sord[-1]]]
    sigma=max([1]+[(bfs(H,h[u])[0][h[v]]+bfs(A,u)[0][v]-1)//bfs(A,u)[0][v] for u,v in itertools.combinations(sorted(S),2)])
    Q={}
    for l,r,a,z in zip(centers,centers[1:],targets,targets[1:]):
        for i,v in enumerate(host_path(r-l,H,a,z),l):
            if i in Q:check(Q[i]==v,'literal_interval_join')
            Q[i]=v
    F={u:Q[g[u]] for u in g}
    for u in S:check(F[u]==h[u],'literal_prescribed_terminal')
    for u,v in edges(A):check(bfs(H,F[u])[0][F[v]]<=1000*(q+1)**4*(b+1)*sigma,'extension_edge_stretch')
    check(max(collections.Counter(F.values()).values())*N<=10000*(q+1)**5*max(n,N),'extension_congestion')
    C['whole_extension_instances']+=1

def random_graph(n):
    E={tuple(sorted((i,rng.randrange(i)))) for i in range(1,n)}
    for u,v in itertools.combinations(range(n),2):
        if rng.random()<.14:E.add((u,v))
    return graph(n,E)

# Exhaustive connected small topologies and nonempty terminal sets, with literal varied host.
for n in range(2,5):
    ee=list(itertools.combinations(range(n),2))
    for mask in range(1,1<<len(ee)):
        A=graph(n,[e for i,e in enumerate(ee) if mask>>i&1])
        if len(bfs(A,0)[0])!=n:continue
        for s in range(1,1<<n):
            S={i for i in range(n) if s>>i&1};order=list(range(n));rng.shuffle(order)
            N=rng.randrange(1,7);H=random_graph(N);h={x:rng.randrange(N) for x in S}
            run(A,order,S,H,h)
for i in range(170):
    n=rng.randrange(5,35);N=rng.randrange(1,30);A=random_graph(n);order=list(range(n));rng.shuffle(order)
    S=set(rng.sample(order,rng.randrange(1,min(n,8)+1)));H=random_graph(N);h={x:rng.randrange(N) for x in S};run(A,order,S,H,h)
# Independent literal path guards for star and long path hosts, extreme aspect ratios.
for N in range(2,20):
    for H in [graph(N,[(0,i) for i in range(1,N)]),graph(N,[(i-1,i) for i in range(1,N)])]:
        for M in range(1,40,4):host_path(M,H,0,N-1)
# Endpoint hitting-set coverage using explicit quotient-block sets; recurrence integers.
for d in range(2,15):
    for ell in range(3,10):
        J=[set(range(i*(14*d+3),i*(14*d+3)+7*d+1)) for i in range(ell+1)]
        P=[set(range(i*(14*d+3)+7*d+1,i*(14*d+3)+13*d+2)) for i in range(ell+1)]
        first=J[0]|P[0]|J[1];last=J[ell]|P[ell]
        check(len(first)<=22*d and len(last)<=22*d,'corrected_endpoint_cover')
        check(36*d*d*max(len(first),len(last))<=792*d**3,'corrected_endpoint_hitting_bound')
for k in range(1,45):
    a=1000*(k+1)**24;B=1
    for depth in range(k):B*=a;check(B==a**(depth+1),'linear_width_recurrence')
print(json.dumps({'checks':dict(sorted(C.items())),'total_checks':sum(C.values())},sort_keys=True,indent=2))
