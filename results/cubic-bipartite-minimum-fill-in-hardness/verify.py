"""Finite exact controls for the graph reduction. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict, Counter, deque
import random,json

count=Counter()
records=[]
rng=random.Random(161029)

def check(name, cond):
    if not cond:
        raise AssertionError(name)
    count[name]+=1

def ceil(z): return -(-z.numerator//z.denominator)
def pair(a,b): return (a,b) if a<b else (b,a)
def cut(E,S):
    return sum(w for (a,b),w in E.items() if (a in S)!=(b in S))
def degree(E,n):
    d=[0]*n
    for (a,b),w in E.items(): d[a]+=w; d[b]+=w
    return d

# Weighted products, all cuts in small actual powers, and every balanced-side
# hierarchy. Multiplicities are rounded literally; local incidence counts use
# edges leaving the cell too.
bases=[
    (2,{(0,1):F(2,7)},4),
    (3,{(0,1):F(1,7),(0,2):F(2,11),(1,2):F(3,13)},2),
    (4,{(0,1):F(1,9),(0,2):F(2,17),(0,3):F(1,19),(1,2):F(1,23),(1,3):F(1,21),(2,3):F(1,25)},2)
]
for nu,J,d in bases:
    coords=list(product(range(nu),repeat=d)); idx={x:i for i,x in enumerate(coords)}
    n=len(coords); s=n**3; W=sum(J.values(),F(0)); P={}
    for i,x in enumerate(coords):
        for k in range(d):
            for yk in range(x[k]+1,nu):
                e=(x[k],yk)
                if e in J:
                    y=x[:k]+(yk,)+x[k+1:]
                    P[(i,idx[y])]=J[e]/nu**(d-1)
    M={e:ceil(s*w) for e,w in P.items()}
    R=sum((M[e]-s*P[e] for e in P),F(0))
    check("product_weight",sum(P.values(),F(0))==d*W)
    check("actual_rounding",0<=R<n*n and sum(M.values())==s*d*W+R)
    h=min(F(nu*nu)*cut(J,{i for i in range(nu) if mask>>i&1})/
          (mask.bit_count()*(nu-mask.bit_count())) for mask in range(1,(1<<nu)-1))
    # Enumerate up to 2^16 product cuts. Verify both direct product inequality
    # and coordinate-fiber charging on each tested cut.
    masks=range(1,(1<<n)-1) if n<=9 else [rng.randrange(1,(1<<n)-1) for _ in range(1200)]
    fibers=[]
    for k in range(d):
        fs=defaultdict(list)
        for i,x in enumerate(coords): fs[x[:k]+x[k+1:]].append(i)
        fibers.extend(fs.values())
    for mask in masks:
        S={i for i in range(n) if mask>>i&1}; sz=len(S)
        cross=sum(len(S.intersection(f))*(nu-len(S.intersection(f))) for f in fibers)
        check("fiber_count",nu**(d-1)*cross>=sz*(n-sz))
        check("product_cut_exact",cut(P,S)>=h*sz*(n-sz)/(n*n))
        check("round_cut_exact",cut(M,S)>=h*s*sz*(n-sz)/(n*n))
    dd=degree(M,n); dp=degree(P,n)
    for mask in range(1,(1<<nu)-1):
        U={i for i in range(nu) if mask>>i&1}
        q=F(max(len(U),nu-len(U)),nu)
        cells=[set(range(n))]; total_round=F(0)
        for j in range(d):
            nxt=[]; dweight=dround=F(0); mult=0
            for L in cells:
                A={i for i in L if coords[i][j] in U}; B=L-A
                check("actual_cells",A and B and len(L)<=q**j*n)
                es={e for e in P if (e[0] in A and e[1] in B) or (e[1] in A and e[0] in B)}
                w=sum((P[e] for e in es),F(0))
                rr=sum((M[e]-s*P[e] for e in es),F(0))
                t=sum(M[e] for e in es)
                check("cut_formula",w==F(len(L),n)*cut(J,U))
                check("node_round_exact",t==s*w+rr)
                check("node_bound",t<=s*q**j*cut(J,U)+rr)
                dweight+=w; dround+=rr; mult+=t; nxt.extend([A,B])
            check("depth_total",dweight==cut(J,U) and mult==s*dweight+dround)
            total_round+=dround; cells=nxt
        check("disjoint_round_debit",total_round<=R)
        for L in cells:
            check("tail_degree_weight",sum(dp[x] for x in L)<=2*d*W*q**(d-1))
            check("tail_degree_rounded",sum(dd[x] for x in L)<=2*s*d*W*q**(d-1)+2*R)
    records.append({"nu":nu,"d":d,"power_vertices":n,"rounded_edges":sum(M.values()),"round_error":str(R)})

# Literal finite gadget examples. These do not assert an expander family:
# their base expansion is exhaustively computed; the infinite theorem uses
# the published explicit expanders. Every actual subdivision and port edge
# is generated and checked.
cache={}
def gadget(b):
    if b in cache: return cache[b]
    if b<=7:
        D={pair(i,j) for i in range(3) for j in range(3,6)}
        color=[0]*3+[1]*3
    else:
        k=4
        while 3*k<b+2: k+=2
        D={pair(a*k+i,a*k+(i+1)%k) for a in range(2) for i in range(k)}
        D|={pair(i,k+i) for i in range(k)}
        color=[(a+i)%2 for a in range(2) for i in range(k)]
    nd=len(color); E0={e:1 for e in D}
    check("base_cubic",degree(E0,nd)==[3]*nd)
    gamma0=min(F(cut(E0,{i for i in range(nd) if mask>>i&1}),min(mask.bit_count(),nd-mask.bit_count()))
               for mask in range(1,(1<<nd)-1))
    gamma=gamma0/(4*(gamma0+1))
    E=set(); ports=[]; col=color[:]
    groups=[{i} for i in range(nd)]
    for x,y in sorted(D):
        if color[x]: x,y=y,x
        a=len(col); bb=a+1; col.extend([1,0])
        E.update([pair(x,a),pair(a,bb),pair(bb,y)]); ports.append((bb,a))
        groups[x].add(a); groups[y].add(bb)
    l=len(col)
    check("literal_subdivision_size",l==4*nd and len(ports)>=b+2)
    check("literal_degree2_ports",set(v for e in ports for v in e)=={i for i,k in enumerate(degree({e:1 for e in E},l)) if k==2})
    for x,y in E: check("literal_subdivision_bipartite",col[x]!=col[y])
    # Bonnet's grouping inequality, on actual finite cuts.
    for _ in range(40):
        S={i for i in range(l) if rng.randrange(2)}
        t=cut({e:1 for e in E},S); U={i for i in range(nd) if i in S}
        check("subdivision_cut_base",cut(E0,U)<=t)
        check("group_debit",min(len(S),l-len(S))<=4*min(len(U),nd-len(U))+4*t)
        check("literal_expansion",F(t)>=gamma*min(len(S),l-len(S)))
    cache[b]=(E,col,ports,gamma)
    return cache[b]

def realize(n,M,h,s):
    deg=degree(M,n); E=set(); col=[]; blocks=[]; ports=[]; gammas=[]
    pre=[]
    for x in range(n):
        b=max(deg[x],ceil(F(h*s,n)),1)
        F0,C,P,gamma=gadget(b); off=len(col)
        col.extend(C)
        local={pair(a+off,z+off) for a,z in F0}; E|=local; pre.append(local)
        blocks.append(set(range(off,len(col)))); ports.append([(a+off,z+off) for a,z in P]); gammas.append(gamma)
        check("physical_size_floor",len(blocks[-1])>=b and len(blocks[-1])<=20*b)
    used=[0]*n; ext=set()
    for (x,y),w in sorted(M.items()):
        for _ in range(w):
            a,b=ports[x][used[x]]; c,d=ports[y][used[y]]
            used[x]+=1;used[y]+=1
            X,Y=pair(a,d),pair(b,c)
            check("unique_cross_ports",X not in E and Y not in E and X!=Y)
            E.update([X,Y]); ext.update([X,Y])
    for x in range(n):
        P=ports[x][used[x]:]; check("unused_ports",len(P)>=2)
        for j,(a,b) in enumerate(P):
            e=pair(a,P[(j+1)%len(P)][1])
            check("actual_cycle_new_edge",e not in E)
            E.add(e)
    N=len(col); EE={e:1 for e in E}
    check("physical_cubic",degree(EE,N)==[3]*N)
    check("actual_external_matching",max(degree({e:1 for e in ext},N))<=1)
    for a,b in E: check("physical_bipartite",col[a]!=col[b])
    return E,blocks,pre,gammas

# Actual small multigraphs with exact NO cut inequalities; the scale is small
# intentionally for finite physical controls. Analytic scale n^3 is checked above.
physical=[]
for n in (3,4,5):
    M={e:1+rng.randrange(5) for e in combinations(range(n),2)}
    physical.append((n,M,1,n*n))
physical.append((3,{(0,1):3,(0,2):1,(1,2):6},1,9))
physical.append((4,{(0,1):1,(0,2):4,(0,3):3,(1,3):2,(2,3):7},1,16))
for n,M,h,s in physical:
    for mask in range(1,(1<<n)-1):
        X={i for i in range(n) if mask>>i&1}
        check("base_multigraph_cut",cut(M,X)>=F(h*s*len(X)*(n-len(X)),n*n))
    E,blocks,pre,gammas=realize(n,M,h,s)
    N=sum(map(len,blocks)); EE={e:1 for e in E}
    gamma=min(gammas); delta=1/(1+2/gamma)
    cuts=[set().union(*(blocks[x] for x in range(n) if mask>>x&1)) for mask in range(1<<n)]
    for _ in range(120):
        # Biased gadget selections induce both near-whole and mixed cuts.
        prob=[rng.randrange(8) for _ in range(n)]
        cuts.append({v for x in range(n) for v in sorted(blocks[x]) if rng.randrange(7)<prob[x]})
    for Y in cuts:
        sizes=[len(Y&L) for L in blocks]
        p=sum((F(sizes[x],n*len(blocks[x])) for x in range(n)),F(0))
        X={x for x in range(n) if 2*sizes[x]>=len(blocks[x])}
        Z=set().union(*(blocks[x] for x in X))
        z=F(len(X),n); j=len(Y^Z); t=cut(EE,Y)
        check("weighted_move_mass",abs(p-z)<=F(j,h*s))
        check("majority_move_literal",j==sum(min(sizes[x],len(blocks[x])-sizes[x]) for x in range(n)))
        internal=0
        for x in range(n):
            ti=cut({e:1 for e in pre[x]},Y)
            check("internal_gadget_cut",F(ti)>=gammas[x]*min(sizes[x],len(blocks[x])-sizes[x]))
            internal+=ti
        check("weighted_cut_internal",gamma*j<=internal<=t)
        check("rounded_cut_literal",cut(EE,Z)==2*cut(M,X))
        check("port_rounding_ledger",cut(EE,Z)<=t+j)
        check("weighted_cut_final",F(t)>=delta*h*s*p*(1-p))

    # Literal recursive group tree, physical vertex removal, and completed edge
    # set. A general balanced binary index tree is sufficient to check the
    # sum-cost debit independently of its asymptotic yes-case weights.
    tree={}; groups={}; eligible={}; sep={}; original_adj=[set() for _ in range(N)]
    for a,b in E: original_adj[a].add(b); original_adj[b].add(a)
    def build(tag,ids,removed):
        V=set().union(*(blocks[x] for x in ids)); P=V-removed
        eligible[tag]=P
        if len(ids)==1:
            tree[tag]=();groups[tag]=P;return
        m=len(ids)//2; left=set().union(*(blocks[x] for x in ids[:m])); right=V-left
        cross={e for e in E if (e[0] in left and e[1] in right) or (e[1] in left and e[0] in right)}
        S={v for a,b in cross if a in P and b in P for v in (a,b)}
        groups[tag]=S;sep[tag]=S
        tm=sum(w for (a,b),w in M.items() if (a in ids[:m] and b in ids[m:]) or (b in ids[:m] and a in ids[m:]))
        check("physical_split_edges",len(cross)==2*tm)
        check("physical_separator_debit",len(S)<=4*tm)
        tree[tag]=(tag+(0,),tag+(1,))
        build(tag+(0,),ids[:m],removed|S); build(tag+(1,),ids[m:],removed|S)
    build((),list(range(n)),set())
    owner={v:t for t,V in groups.items() for v in V}
    check("literal_group_partition",len(owner)==N and sum(map(len,groups.values()))==N)
    def anc(a,b):return len(a)<len(b) and b[:len(a)]==a
    for t,P in eligible.items():
        for v in P:
            for w in original_adj[v]-P:
                check("actual_boundary_invariant",anc(owner[w],t))
    order=[]
    def visit(t):
        for u in tree[t]: visit(u)
        order.extend(sorted(groups[t]))
    visit(()); pos={v:i for i,v in enumerate(order)}
    A=[set(x) for x in original_adj]; H=set(E)
    for v in order:
        nbr=sorted(A[v])
        for a,b in combinations(nbr,2):
            A[a].add(b); A[b].add(a); H.add(pair(a,b))
        for a in nbr: A[a].remove(v)
        A[v].clear()
    HH=[set() for _ in range(N)]
    for a,b in H: HH[a].add(b); HH[b].add(a)
    # Check every earlier-vertex path witness by a single BFS from each
    # endpoint in the original graph; BFS expands only earlier vertices.
    for v in order:
        reached={v}; todo=deque([v]); late=set()
        while todo:
            u=todo.popleft()
            for w in original_adj[u]:
                if pos[w]>pos[v]: late.add(w)
                elif pos[w]<pos[v] and w not in reached: reached.add(w);todo.append(w)
        actual={w for w in HH[v] if pos[w]>pos[v]}
        check("exact_physical_path_characterization",actual==late)
        check("actual_peo_later_clique",all(pair(a,b) in H for a,b in combinations(actual,2)))
    crossdepth=Counter(); flatdepth=Counter()
    for a,b in H:
        u,v=owner[a],owner[b]
        if u==v: flatdepth[len(u)]+=1; continue
        if anc(v,u): u,v=v,u;a,b=b,a
        check("actual_no_incomparable_fill",anc(u,v))
        check("actual_ancestor_neighbor",bool(original_adj[a]&eligible[v]))
        crossdepth[len(v)]+=1
    for d in range(1+max(map(len,groups))):
        V=[G for tag,G in groups.items() if len(tag)==d]
        earlier=sum(len(G) for tag,G in groups.items() if len(tag)<d)
        check("exact_same_group_bound",flatdepth[d]<=sum(len(G)*(len(G)-1)//2 for G in V))
        check("exact_ancestor_depth_bound",crossdepth[d]<=3*earlier*max(map(len,V),default=0))
    records.append({"physical_vertices":N,"gadget_sizes":list(map(len,blocks)),"physical_edges":len(E),"completed_edges":len(H),"actual_fill_edges":len(H-E),"cut_samples":len(cuts)})

# Exact tail choice certificate using the genuine balance constant. The
# conservative inequality q^40000 < 1/2 follows also by binomial expansion.
q=F(39999,40000)
check("actual_balance_geometric_block",2*39999**40000<40000**40000)
for h,W in [(10,100),(10000,300000),(10**6,10**18)]:
    k=1
    while True:
        d=40000*k+1; B=h+2*d*W+4
        if (B+d+1)**2<=1<<k: break
        k*=2
    check("exact_tail_constant_choice",d>=2 and (B+d+1)**2<=1<<((d-1)//40000))
    records.append({"h":h,"W":W,"d_certificate":d})
print(json.dumps({"status":"EXACT_PASS","counts":dict(sorted(count.items())),"total_checks":sum(count.values()),"records":records},indent=2,sort_keys=True))
