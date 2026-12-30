from collections import Counter
from itertools import permutations, product, combinations
from fractions import Fraction
from math import factorial, isqrt
import random, json

counts=Counter()

def ck(name, value):
    assert value, name
    counts[name]+=1

def pack(lists, M, N):
    adj=[list(x) for x in lists]+[[] for _ in range(N-M)]
    for x in range(M):
        for y in adj[x]:
            if y>=M: adj[y].append(x)
    return tuple(tuple(x) for x in adj)

def forests(adj):
    n=len(adj)
    par=list(range(n))
    def root(x):
        while par[x]!=x: x=par[x]
        return x
    for u,row in enumerate(adj):
        ck("simple_no_duplicate_ports",len(row)==len(set(row)) and u not in row)
        for v in row:
            ck("reciprocal_edge",u in adj[v])
            if u<v:
                a,b=root(u),root(v)
                ck("literal_forest_union",a!=b)
                par[a]=b

def build_neutral(M,D):
    N=M*(D+1)-2
    for uv,vv in product(range(D),repeat=2):
        symbolic=[[None]*D for _ in range(M)]
        symbolic[0][uv]=1; symbolic[1][vv]=0
        slots=[(x,i) for x in range(M) for i in range(D) if symbolic[x][i] is None]
        for leaves in permutations(range(M,N)):
            ll=[row[:] for row in symbolic]
            for (x,i),v in zip(slots,leaves): ll[x][i]=v
            yield ll

def actual_direct(M,D,s,z,S):
    N=M*(D+1)-2
    others=[1-z]+list(S)
    choices=[]
    red={x:[] for x in range(M)}
    red[z]=others
    for x in others: red[x]=[z]
    for x in range(M): choices.append(list(permutations(range(D),len(red[x]))))
    for positions in product(*choices):
        ll=[[None]*D for _ in range(M)]
        for x in range(M):
            for i,y in zip(positions[x],red[x]): ll[x][i]=y
        slots=[(x,i) for x in range(M) for i in range(D) if ll[x][i] is None]
        for leaves in permutations(range(M,N),len(slots)):
            rr=[row[:] for row in ll]
            for (x,i),y in zip(slots,leaves): rr[x][i]=y
            yield pack(rr,M,N)

def check_world(M,D,s):
    N=M*(D+1)-2
    # Compare exact counts for every listed-port graph against independent direct
    # generation of the conditioned actual distribution.
    all_targets={(z,S):Counter() for z in [0,1] for S in combinations(range(2,M),s-1)}
    for rows in build_neutral(M,D):
        counts["literal_neutral_port_arrangements"]+=1
        for (z,S),dest in all_targets.items():
            pos=[i for i,y in enumerate(rows[z]) if y>=M]
            for first in permutations(pos,len(S)):
                for second in product(range(D),repeat=len(S)):
                    a=[list(r) for r in rows]
                    removed=[]
                    for x,i,j in zip(S,first,second):
                        removed.extend([a[z][i],a[x][j]])
                        a[z][i]=x; a[x][j]=z
                    adj=pack(a,M,N)
                    dest[adj]+=1
                    ck("exact_rewire_isolated",len(set(removed))==2*(s-1) and all(not adj[y] for y in removed))
                    ck("persistent_red_query",1 in adj[0] and 0 in adj[1])
                    ck("core_degree_guard",all(len(row)==D for row in adj[:M]))
                    ck("literal_red_star",{tuple(sorted([u,v])) for u in range(M) for v in adj[u] if v<M}=={tuple(sorted([z,v])) for v in [1-z]+list(S)})
                    counts["literal_rewired_worlds"]+=1
    for (z,S),dest in all_targets.items():
        independent=Counter(actual_direct(M,D,s,z,S))
        ck("literal_marginal_support",dest.keys()==independent.keys())
        a=sum(dest.values()); b=sum(independent.values())
        for g,v in independent.items():
            ck("exact_marginal_multiplicity",dest[g]*b==v*a)
        # One representative per all output assignments with smallest test;
        # more cases sampled reproducibly for larger supports.
        sample=sorted(dest)
        stride=max(1,len(sample)//32)
        for g in sample[::stride]:
            forests(g)
    return sorted(all_targets.values(),key=len)[0].most_common(1)[0][0]

def leaf_assignments(M,D):
    sizes=[D-1,D-1]+[D]*(M-2)
    L=sum(sizes)
    # A projection of the uniform port arrangement: each allocation has
    # the same multiplicity of internal port permutations.
    def go(x,rem,arr):
        if x==M:
            yield tuple(arr)
            return
        for take in combinations(rem,sizes[x]):
            a=arr[:]
            for y in take: a[y]=x
            t=set(take)
            yield from go(x+1,[y for y in rem if y not in t],a)
    return list(go(0,list(range(L)),[None]*L))

def check_negative_constraints(M,D,seed):
    rng=random.Random(seed)
    universe=leaf_assignments(M,D); L=len(universe[0])
    counts["leaf_allocations_enumerated"]+=len(universe)
    for it in range(120):
        real=rng.choice(universe)
        y=rng.randrange(L)
        other=[z for z in range(L) if z!=y]
        rng.shuffle(other)
        q=rng.randrange(D//4+1)
        p=rng.randrange(M//4+1)
        known={z:real[z] for z in other[:q]}
        neg=[]
        for _ in range(p):
            z=rng.choice(other+[y])
            x=rng.choice([x for x in range(M) if x!=real[z]])
            neg.append((z,x))
        U=set(known)|{z for z,x in neg if z!=y}
        E={x for z,x in neg if z==y}
        good=[a for a in universe if all(a[z]==x for z,x in known.items()) and all(a[z]!=x for z,x in neg)]
        ck("nonempty_conditional_transcript",bool(good))
        den=L-2*(q+p)-1-p*D
        for x in range(M):
            sub=[a for a in good if a[y]==x]
            ck("conditional_positive_exact_bound",len(sub)*den<=D*len(good))
            targets=Counter()
            for a in sub:
                for z in range(L):
                    if z!=y and z not in U and a[z] not in E:
                        b=list(a); b[z],b[y]=b[y],b[z]; b=tuple(b)
                        ck("swap_preserves_constraints",all(b[v]==w for v,w in known.items()) and all(b[v]!=w for v,w in neg))
                        targets[b]+=1
            ck("swap_preimage_bound",all(v<=D for v in targets.values()))
            ck("swap_lower_count",sum(targets.values())>=len(sub)*den)
            counts["conditional_assignments"]+=len(good)

def check_lift(adj,a):
    N=len(adj)
    classes=[[[] for _ in range(N*a)] for k in range(a)]
    all_edges=set()
    for u in range(N):
        for v in adj[u]:
            if u<v:
                for j in range(a):
                    for i in range(a):
                        x=u*a+i;y=v*a+(i+j)%a
                        ck("literal_lift_edge_unique",(x,y) not in all_edges)
                        all_edges.add((x,y))
                        classes[j][x].append(y); classes[j][y].append(x)
                for i in range(a):
                    for k in range(a):
                        ck("complete_bipartite_lift",(u*a+i,v*a+k) in all_edges)
    for sub in classes:
        forests(sub)
    ck("lift_edge_count",len(all_edges)==a*a*sum(map(len,adj))//2)

def check_budget_rounding():
    rng=random.Random(1719)
    cden=10**6
    for _ in range(12000):
        s=rng.randrange(16,256)
        f=rng.randrange(1000001,20000000)
        B=f*s*s
        limit=B//(s*s*cden)
        q=rng.randrange(limit)
        pmax=limit//(q+1)-1
        p=rng.randrange(pmax+1)
        M=isqrt(B*(p+1)//(q+1))
        D=B//M-1
        ck("budget_product_assumption",cden*(q+1)*(p+1)*s*s<=B)
        ck("capacity_integer_guard",M*(D+1)-2<=B and M>=2*s and D>=2*s)
        ck("hard_budget_nonvacuous",4*q<=D and 4*p<=M)
        den=M*D-2-2*(q+p)-1-p*D
        ck("matrix_denominator_guard",4*den>=M*D)
        e=Fraction(q*s,D-1)+Fraction(6*p*s,M-2)
        ck("actual_coupling_budget",e<=Fraction(1,8))
        qo=(D//(32*s))
        ck("truncation_budget",Fraction(qo*s,D-1)+Fraction(1,16)<=Fraction(1,8))
        ck("outdegree_contradiction",Fraction(3*s,8)>Fraction(9*s,160)+Fraction(s,10))

g1=check_world(3,2,2)
g2=check_world(4,2,2)
for g in (g1,g2):
    for a in range(1,6): check_lift(g,a)
for M,D in [(4,2),(5,2),(4,3)]: check_negative_constraints(M,D,1719+M*D)
check_budget_rounding()
print(json.dumps({"checks":dict(sorted(counts.items())),"total":sum(counts.values()),"scope":"exact finite combinatorial port worlds, conditional allocation counts and integer guard witnesses; not hardware"},sort_keys=True, indent=2))
