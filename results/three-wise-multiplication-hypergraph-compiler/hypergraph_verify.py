import itertools,json
from collections import defaultdict
def shell(h,r):
    base=(h-1)*r;L=base**r
    P=defaultdict(list)
    for x in itertools.product(range(r),repeat=r):
        P[sum(t*t for t in x)].append(sum(t*base**i for i,t in enumerate(x)))
    S=max(P.values(),key=lambda z:(len(z),tuple(z)))
    assert len(S)*(r*(r-1)**2+1)>=r**r
    for ss in itertools.product(S,repeat=h-1):
        for u in S:
            if sum(ss)==(h-1)*u: assert all(s==u for s in ss)
    return L,S
def check(h,L,S,lim=None):
    labels=list(itertools.product(range(L),S))
    if lim:labels=labels[:lim]
    maps=[{} for _ in range(h)]
    for j,(a,s) in enumerate(labels):
        e=[a+r*s for r in range(h)]
        assert e[-1]<h*L
        for r in range(h):
            pair=(e[r-1],e[r])
            assert pair not in maps[r]
            maps[r][pair]=j
    # Propagate each start through sparse adjacency, check every compatible cycle.
    nbr=[]
    for P in maps:
        Q=defaultdict(list)
        for (u,v),j in P.items():Q[u].append((v,j))
        nbr.append(Q)
    survivors=[]
    def dfs(start,cur,i,js):
        if i==h:
            if cur==start:
                assert len(set(js))==1
                survivors.append(js[0])
            return
        for v,j in nbr[i][cur]:dfs(start,v,i+1,js+[j])
    for start in list(nbr[0]):dfs(start,start,0,[])
    assert sorted(survivors)==list(range(len(labels)))
    return len(labels)
results=[]
for h,r in [(3,2),(4,2),(5,2),(6,2),(7,2),(3,3),(4,3)]:
    L,S=shell(h,r)
    results.append([h,r,L,len(S),check(h,L,S,20)])
# Exhaustive tensor-factored pair weighting over permutations
counts=[]
for h in range(3,8):
    n=h+1;C=defaultdict(int)
    for p in itertools.permutations(range(n)):
        for v in range(n):
            cy=[x for x in p if x!=v]
            for i,j in zip(cy,cy[1:]+cy[:1]):C[tuple(sorted((i,j)))]+=1
    assert len(C)==n*(n-1)//2 and len(set(C.values()))==1
    import math
    assert next(iter(C.values()))==2*math.factorial(n)
    counts.append([h,len(C),next(iter(C.values()))])
print(json.dumps({"cycle_checks":results,"balanced_graph_counts":counts},sort_keys=True,indent=2))
