from collections import Counter, defaultdict, deque
from itertools import product, combinations
from functools import lru_cache
from pathlib import Path
import random,json
rng=random.Random(402)
Z=Counter()

def test_luo(d):
    assert d>=2
    rings=[];arcs=[];out={};inc={};off=0
    for i in range(d):
        L=list(range(off,off+2*d-1));off+=2*d-1;rings.append(L)
        arcs+=list(zip(L,L[1:]+L[:1]))
        neighbors=[j for j in range(d) if i!=j]
        for k,j in enumerate(neighbors):out[i,j]=L[k+1];inc[j,i]=L[k+d]
    ext=[L[0] for L in rings]
    arcs.extend((out[i,j],inc[i,j]) for i,j in product(range(d),repeat=2) if i!=j)
    C=Counter(i for e in arcs for i in e)
    assert len(arcs)==d*(3*d-2) and len(set(arcs))==len(arcs) and max(C.values())==3
    assert all(C[i]==2 for i in ext)
    ps=product((0,1),repeat=off) if off<=15 else (tuple(rng.randrange(2) for _ in range(off)) for _ in range(500))
    for ix,x in enumerate(ps):
        if off>15 and ix%2==0:
            x=list(x)
            for L in rings:
                if rng.randrange(3): 
                    b=rng.randrange(2)
                    for i in L:x[i]=b
        s=sum(x[i] for i in ext);want=min(s,d-s)
        assert sum(x[a] and not x[b] for a,b in arcs)>=want
        Z['Luo_consistency_profiles']+=1

for a,b,c in product((0,1),repeat=3):
    score=[]
    for w in (0,1):
        score.append(sum((a,b,c,w,not(a and b),not(a and c),not(b and c),bool(a or not w),bool(b or not w),bool(c or not w))))
        Z['ten_clause_profiles']+=1
    assert max(score)==6+bool(a or b or c)
for d in (2,3,4,5,10,20):test_luo(d)

def ball(A,u,r):
    S={u};Q={u}
    for _ in range(r):
        Q={j for i in Q for j in A[i]}-S
        if not Q:break
        S|=Q
    return S

def regular(h,g):
    # Tighter deterministic bound than h^g, by the undirected branching factor h-1.
    k=2*(1+h*sum((h-1)**i for i in range(g)))+4
    A=[set() for _ in range(k)]
    D=set(range(k))
    def add(i,j):
        assert i!=j and j not in A[i]
        A[i].add(j);A[j].add(i)
    while D:
        u=min(D);T=ball(A,u,g-2);v=next((v for v in D if v!=u and v not in T),None)
        if v is not None:
            add(u,v);Z['direct_girth_augmentations']+=1
        else:
            # Try all deficient pairs first: small test also exercises u=v.
            pair=None
            for i in D:
                if i==u:continue
                vv=next((j for j in D if j!=i and j not in ball(A,i,g-2)),None)
                if vv is not None:pair=(i,vv);break
            if pair is not None:
                u,v=pair;add(u,v);Z['direct_girth_augmentations']+=1
            else:
                v=u if len(A[u])<=h-2 else min(D-{u})
                X=ball(A,u,g)|ball(A,v,g)
                x=next(i for i in range(k) if i not in X)
                assert len(A[x])==h
                y=min(A[x]);A[x].remove(y);A[y].remove(x)
                add(u,x);add(v,y)
                Z['girth_rewirings']+=1
                Z['rewirings_same_deficient_vertex']+=(u==v)
        for i in (u,v):
            if len(A[i])==h:D.discard(i)
    E=tuple((a,b) for a in range(k) for b in sorted(A[a]) if a<b)
    assert len(E)==h*k//2 and all(len(a)==h for a in A)
    for a,b in E:
        A[a].remove(b);A[b].remove(a)
        assert b not in ball(A,a,g-2)
        A[a].add(b);A[b].add(a)
        Z['all_edges_independent_girth_checks']+=1
    return k,E
for h,g in ((2,3),(2,5),(2,7),(2,10),(4,3),(4,4),(6,3)):
    regular(h,g)
    Z['constructed_degree_girth_instances']+=1

def degrees(n,E):
    A=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E):
        A[a].append((b,i));A[b].append((a,i))
    return A

def evenize(n,E,k,L):
    A=degrees(n,E);odd=[i for i,a in enumerate(A) if len(a)%2]
    C=degrees(k,L)
    assert all(len(c)==len(odd) for c in C)
    port={(i,t):z for i,adj in enumerate(C) for (_,t),z in zip(sorted(adj),odd)}
    W=[(i*n+a,i*n+b) for i in range(k) for a,b in E]
    W.extend((i*n+port[i,t],j*n+port[j,t]) for t,(i,j) in enumerate(L))
    assert len({tuple(sorted(x)) for x in W})==len(W)
    assert all(len(a) in (2,4) for a in degrees(n*k,W))
    return W

def all_cycles(n,E):
    A=degrees(n,E);C=set()
    for i,(a,b) in enumerate(E):
        if a==b:C.add(1<<i)
    for s in range(n):
        def dfs(a,V,M):
            for b,i in A[a]:
                if (M>>i)&1:continue
                if b==s and M:
                    C.add(M|(1<<i))
                elif b>s and b not in V:
                    dfs(b,V|{b},M|(1<<i))
        dfs(s,{s},0)
    return C

def packing(n,E):
    C=all_cycles(n,E);P=[[] for _ in E]
    for mask in C:
        for i in range(len(E)):
            if (mask>>i)&1:P[i].append(mask)
    @lru_cache(None)
    def opt(M):
        if not M:return 0
        e=M&-M;i=e.bit_length()-1
        o=opt(M^e)
        for c in P[i]:
            if c&M==c:o=max(o,1+opt(M^c))
        return o
    ans=opt((1<<len(E))-1);Z['exact_maxpacking_subproblems']+=opt.cache_info().misses
    Z['enumerated_base_and_mixed_circuits']+=len(C)
    return ans,C

def euler_words(n,E):
    A=degrees(n,E);used=set();words=[]
    for s in range(n):
        if not any(i not in used for _,i in A[s]):continue
        Q=[s];W=[]
        while Q:
            i=Q[-1]
            while A[i] and A[i][-1][1] in used:A[i].pop()
            if A[i]:
                j,t=A[i].pop();Q.append(j);used.add(t)
            else:W.append(Q.pop())
        W=W[::-1]
        assert W[0]==W[-1];words.append(W[:-1])
    assert len(used)==len(E)
    return words

def interlace(n,words):
    P=[None]*n;A=[0]*n
    for w in words:
        positions=defaultdict(list)
        for i,j in enumerate(w):positions[j].append(i)
        for j,L in positions.items():
            assert len(L)==2 and P[j] is None
            P[j]=L
        for a,b in combinations(sorted(positions),2):
            l,r=P[a];s,t=P[b]
            if (l<s<r) != (l<t<r):
                A[a]^=1<<b;A[b]^=1<<a
    assert None not in P
    return A
def max_nullity(A):
    n=len(A);best=0
    for M in range(1<<n):
        I=[i for i in range(n) if (M>>i)&1]
        Q=[A[i]&M for i in I]
        B=0
        for v in range(1<<len(I)):
            row=[q^(((v>>j)&1)<<i) for j,(q,i) in enumerate(zip(Q,I))]
            P={}
            for r in row:
                while r:
                    b=r&-r
                    if b in P:r^=P[b]
                    else:P[b]=r;break
            B=max(B,len(I)-len(P))
        best=max(best,B);Z['circle_binary_principal_diagonal_states']+=1<<len(I)
    return best

fixtures=[(2,((0,1),)),
          (3,((0,1),(1,2))),
          (4,((0,1),(1,2),(0,2),(2,3))),
          (4,((0,1),(1,2),(2,3)))]
for n,E in fixtures:
    for k in (3,4):
        W=evenize(n,E,k,tuple((i,(i+1)%k) for i in range(k)))
        b,_=packing(n,E);c,S=packing(n*k,W)
        assert k*b<=c<=k*b+1
        assert all(z==0 or z>=k for z in [(s>>len(E)*k).bit_count() for s in S])
        Z['exact_layered_graphs']+=1
        if n*k>12:continue
        L=[(i,i) for i,a in enumerate(degrees(n*k,W)) if len(a)==2]
        T=W+L
        Wd=euler_words(n*k,T)
        c4,_=packing(n*k,T)
        assert c4==c+len(L)
        assert c4==len(Wd)+max_nullity(interlace(n*k,Wd))
        Z['integrated_euler_circle_instances']+=1

# Layer-cycle projection stress in degree four with independently selected walks.
n=4;base=((0,1),(0,2),(0,3));k,L=regular(4,4)
W=evenize(n,base,k,L);A=degrees(n*k,W)
for j in range(1800):
    s=rng.randrange(len(A));pos={s:0};path=[];a=s
    while True:
        candidates=[(b,i) for b,i in A[a] if i not in path]
        if not candidates:break
        b,i=rng.choice(candidates);path.append(i)
        if b in pos:
            C=path[pos[b]:];ports=[t-k*len(base) for t in C if t>=k*len(base)]
            assert not ports or len(ports)>=4
            if ports:
                assert len(ports)==len(set(ports))
                H=Counter(i for t in ports for i in L[t])
                assert all(d%2==0 for d in H.values())
                Z['sampled_mixed_simple_cycles']+=1
            break
        pos[b]=len(path);a=b
assert Z['girth_rewirings']>0 and Z['sampled_mixed_simple_cycles']>0
O={'status':'PASS',**Z}
print(json.dumps(O,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(O,indent=2)+'\n')

