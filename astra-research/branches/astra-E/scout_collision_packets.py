"""Find small nontrivial local rank-compression packets in coloured factor-collision graph."""
from collections import Counter,defaultdict
from itertools import permutations,combinations,product
import gzip,json,sys
from pathlib import Path
from time import perf_counter
from merge_weighted_pairs_exact import load,read,norm
HERE=Path(__file__).resolve().parent
P=10000019


def rank(V,p=P):
    B={}
    for r in sorted(V,key=len):
        q={i:x%p for i,x in r if x%p}
        while q:
            h=min(q);t=q[h];r0=B.get(h)
            if r0 is None:
                c=pow(t,-1,p);B[h]={i:x*c%p for i,x in q.items()};break
            for i,k in r0.items():
                b=(q.get(i,0)-t*k)%p
                if b:q[i]=b
                else:q.pop(i,None)
    return len(B)


def run(p):
    t0=perf_counter();D=[{} for _ in range(3)];U=[[] for _ in range(3)];G=[defaultdict(list) for _ in range(3)];L=[]
    with gzip.open(p,'rt') as s:
        shape,n=load(s)
        for k,r in enumerate(s):
            _,V=read(r);I=[]
            for f,m in enumerate(V):
                v,_=norm(m);i=D[f].get(v)
                if i is None:i=len(U[f]);D[f][v]=i;U[f].append(v)
                I.append(i);G[f][i].append(k)
            L.append(tuple(I))
    assert len(L)==n
    for a in D:a.clear()
    root=list(range(n));size=[1]*n
    def get(x):
        while root[x]!=x:root[x]=root[root[x]];x=root[x]
        return x
    def union(a,b):
        a,b=get(a),get(b)
        if a==b:return
        if size[a]<size[b]:a,b=b,a
        root[b]=a;size[a]+=size[b]
    for j in range(3):
        for g in G[j].values():
            for k in g[1:]:union(g[0],k)
    P0=defaultdict(list)
    for i in range(n):P0[get(i)].append(i)
    comps=sorted(P0.values(),key=lambda x:-len(x));Z=Counter(map(len,comps));large=Z.copy();large.pop(1,None)
    print('components',n,len(comps),'non-singleton sizes',sorted(large.items()),'secs',round(perf_counter()-t0,2),flush=True)
    small=[];unresolved=[]
    for g in comps:
        if len(g)<3:continue
        if len(g)>128:
            unresolved.append(dict(size=len(g),first=g[0]));continue
        d=[rank([U[j][L[i][j]] for i in g]) for j in range(3)]
        if max(d)<len(g):small.append(dict(size=len(g),factor_ranks_mod=d,ids=g))
    print('components with all spans deficient',[(i['size'],i['factor_ranks_mod'],i['ids'][:3]) for i in small[:30]],'total',len(small),'unresolved',unresolved[:15],flush=True)
    edges=[[(u,v) for g in D0.values() for u,v in combinations(g,2)] for D0 in G]
    adjacent=[defaultdict(set) for a in range(3)]
    for i,E in enumerate(edges):
        for a,b in E: adjacent[i][a].add(b);adjacent[i][b].add(a)
    q=set()
    for i,j,k in permutations(range(3)):
        for a,b in edges[i]:
            for c in set.union(set(adjacent[j].get(a,())),set(adjacent[j].get(b,()))):
                if c in (a,b): continue
                for d in set.union(*(set(adjacent[k].get(x,())) for x in (a,b,c))):
                    if d not in (a,b,c):q.add(tuple(sorted((a,b,c,d))))
    stats=Counter(tuple(rank([U[j][L[i][j]] for i in g]) for j in range(3)) for g in q)
    print('3-colour connected four packets',len(q),stats,flush=True)
    ans=dict(source=p,shape=shape,rank=n,component_sizes=dict(sorted(Z.items())),eligible_components=small,
             unresolved_components=unresolved,connected_four_colour_packets=sorted(q),packet_factor_profiles={str(k):v for k,v in sorted(stats.items())})
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-collision-packets.json')).write_text(json.dumps(ans,indent=2))

if __name__=='__main__':run(sys.argv[1])
