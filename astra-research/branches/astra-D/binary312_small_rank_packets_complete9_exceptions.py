"""Finite abstract kernel profiles for the width-9 exceptional case."""
from binary312_small_rank_packets_complete6_replay import *
from itertools import permutations
def w(t):
    return sum(1<<j for j in t)
def code(K):
    X=Linear(K)
    return tuple(sorted(span(list(X.p.values()))))
def pmap(K,p):
    return tuple(sorted(sum(1<<p[j]for j in bits(z)) for z in K))
def bm(m):
    F={code([])};cur=F;P=[]
    for d in range(1,m+1):
        nexts={code([*x,z])for x in cur for z in range(1,1<<m)if z not in x}
        P.extend(nexts);cur=nexts
    return sorted(c for c in P if len(c)>=4 and all(z.bit_count()!=1 for z in c) and support(c)==(1<<m)-1)
def support(K):
    a=0
    for z in K:a|=z
    return a
def E(a,b):
    return (0,*sorted([3 if (a,b)==(0,1) else w((a,b)),511^(1<<a),511^(1<<b)]))
def localsmall(pos,fixed):
    m=len(pos);fixed=set(fixed);free=[j for j,a in enumerate(pos)if a not in fixed]
    if m not in LS:LS[m]=bm(m)
    P=[]
    for q in permutations(free):
        p=list(range(m))
        for x,y in zip(free,q):p[x]=y
        P.append(p)
    K={min(pmap(H,p)for p in P)for H in LS[m]}
    return sorted(tuple(sorted(sum(1<<pos[j]for j in bits(z))for z in h))for h in K)
def generators():
    e0=E(0,1)
    pairs=list(combinations(range(9),2))
    keep=set()
    for a,b in pairs:
        if(a,b)==(0,1):continue
        for c,d in pairs:
            if(c,d)in ((0,1),(a,b)):continue
            pp=((0,1),(a,b),(c,d));nodes=sorted(set(sum((list(x)for x in pp),[])))
            m=min(tuple(tuple(sorted(p[nodes.index(j)]for j in x))for x in pp)for p in permutations(range(len(nodes))))
            if m in keep:continue
            keep.add(m)
            yield (e0,E(a,b),E(c,d)),(3,pp)
    for k in ((0,2),(2,3)):
        e1=E(*k);fixed=sorted(set((0,1,*k)));free=[i for i in range(9)if i not in fixed]
        for m in (3,4,5):
            for r in range(0,min(m,len(fixed))+1):
                if m-r>len(free):continue
                for F in combinations(fixed,r):
                    pos=sorted([*F,*free[:m-r]])
                    for K in localsmall(pos,F):yield (e0,e1,K),(2,k,pos)
    seen=set()
    for m,j in ((4,5),(5,5)):
        for S in combinations(range(9),m):
            u=set(S)
            for W in combinations(range(9),j):
                 v=set(W)
                 if len(u|v)!=9:continue
                 code0=tuple((a in u,a in v)for a in (0,1))
                 tag=(m,j,code0)
                 if tag in seen:continue
                 seen.add(tag)
                 L=(u&v)|{0,1}
                 for X,Y in product(localsmall(S,L),localsmall(W,L)):
                     yield (e0,X,Y),(1,S,W)
def run(out):
    F=Counter();seen=set();hits=[];store=[]
    for K,T in generators():
        if K in seen:continue
        seen.add(K)
        s=[support(z)for z in K]
        if any(sum(w>>j&1 for w in s)<2 for j in range(9)):
            F['peel']+=1;continue
        dual=[list(Linear(z).null(9))for z in K];d=tuple(map(len,dual))
        X=[tuple(sum((v>>j&1)<<i for i,v in enumerate(D))for D in dual)for j in range(9)]
        assert all(all(x)for x in X)
        if any(len(Linear(outer(t[(h+1)%3],t[(h+2)%3],d[(h+2)%3])for t in X).p)!=9 for h in range(3)):
            F['paired-dependency']+=1;continue
        assert max(d)==7
        Y=exact_small(d,tuple(sorted(exact(X))),8)
        F[T[0],Y is not None]+=1
        if Y is not None:
            print('abstract rank 8',T,d,flush=True)
            hits.append(dict(tag=T,kernels=K,shape=d,initial=X,solution=Y))
        else:
            store.append(dict(tag=T,kernels=K,shape=d))
    print(sum(F.values()),F,exact_small.cache_info(),flush=True)
    out.write_text(json.dumps(dict(profile_census=[[str(k),v]for k,v in F.items()],actual_kernel_states=len(seen),abstract_leq8=hits,abstract_excluded=store),indent=2))
if __name__=='__main__':
    LS={}
    run(Path('binary312_small_rank_packets_complete9_exceptions_result.json'))
