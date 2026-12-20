#!/usr/bin/env python3
"""Exact rational support fitting on a fixed irreducible companion orbit."""
from semisimple import *
import exterior_matroids as em


def capped_union(labels, raw, held, caps):
    n=len(raw[0]);protection=[];E=[]
    for h in range(2):
        P={}
        for i in held[h]:em.add(P,em.sparse(raw[h][i]),i)
        q=caps[h]-len(P)
        if q<0:return None,None
        E.append([em.eliminate(P,em.sparse(v))[0]for v in raw[h]])
        protection.append(q)
    q=protection;labels=tuple(sorted(labels));owner={}
    while True:
        B=[{},{}]
        for x,h in owner.items():assert em.add(B[h],E[h][x],x)
        R={i:None for i in labels if i not in owner};walk=deque(R);sink=None
        while walk and sink is None:
            i=walk.popleft()
            for h in range(2):
                if owner.get(i)==h:continue
                u,D=em.eliminate(B[h],E[h][i])
                if u and len(B[h])<q[h]:sink=(i,h);break
                adj=[j for j in owner if owner[j]==h]if u else sorted(D)
                for j in adj:
                    if j not in R:R[j]=(i,h);walk.append(j)
        if sink is None:
            d=[min(q[h],em.rank(E[h][i]for i in R))for h in range(2)]
            bound=len(labels)-len(R)+sum(d);assert bound==len(owner)
            assert all(len(B[h])<=q[h]for h in range(2))
            return owner,dict(reached=len(R),ranks=d,bound=bound,available=q)
        i,h=sink;owner[i]=h
        while R[i] is not None:i,h=R[i];owner[i]=h


def full_conjugate(T,rng,span):
    n=len(T)
    for k in range(16):
        H=tuple(tuple(Q(rng.randrange(span))for j in range(n))for i in range(n))
        if ind(H)==n:
            K=tuple(solve_columns(H,x)for x in eye(n));return tuple(lin(H,lin(T,x))for x in K)
    return None


def fit_pair(p,n,blocks,chosen,rng,attempts=25):
    g=len(p);assert n%g==0 and g>1;F=Field(p);T0=companion_vector(F.p,n);d=len(blocks[0][0][1]);caps=(n,n*(g-1));r=[]
    for h in range(2):
        U=[blocks[h][i][0]for i in chosen[h]];k=ind(U)
        if k>caps[h]or em.dense_rank(blocks[h],n*g,d,chosen[h]) is None:return None,'outside universal domain'
        r.append(k)
    span=8*(n*n*g+1)
    for step in range(attempts):
        T=full_conjugate(T0,rng,span)
        if T is None:continue
        A,B,C=basis_graph(T,p,n);G=(A,C);S=[];Y=[]
        for h in range(2):
            V=[(tuple(dot(x,b)for b in G[h]),y)for x,y in blocks[h]]
            if ind(V[i][0]for i in chosen[h])!=r[h]:break
            M=em.dense_rank(V,len(G[h]),d,chosen[h]);assert M is not None
            assert all(tuple(dot(V[i][0],x)for x in M)==V[i][1]for i in chosen[h]);S.append(M);Y.append(V)
        else:return (T,G,S,Y),dict(attempt=step+1,raw_ranks=r)
    return None,'sampling cap, not an obstruction'


def fixture():
    rng=random.Random(995231);exact=0;slots=0;audits=0;worst=0
    for g,n in ((2,2),(2,6),(3,3),(3,6),(3,9),(4,8),(5,5),(6,6)):
        p=(-Q(2),)+(Q(0),)*(g-1)
        for t in range(5):
            def row(k):return tuple(Q(rng.randrange(-2,3))for _ in range(k))
            raw=[];blocks=[]
            for h in range(2):
                M=[row(n*g)for j in range(n*g-2)];H=[row(n*g)for j in range(3)];R=M+H+[tuple(2*x+y for x,y in zip(M[0],M[1]))];raw.append(R)
                blocks.append([(v,tuple(dot(v,x)for x in H))for v in R])
            m=len(raw[0]);held=(tuple(range(t%(n+1))),tuple(range(t%(n+1),t%(n+1)+min(4,n*(g-1)))))
            U=tuple(i for i in range(m)if all(i not in L for L in held));O,D=capped_union(U,raw,held,(n,n*(g-1)));assert O is not None
            chosen=[tuple(held[h])+tuple(i for i in O if O[i]==h)for h in range(2)]
            K,W=fit_pair(p,n,blocks,chosen,rng);assert K is not None,(n,g,t,W)
            worst=max(worst,W['attempt']);slots+=len(O);exact+=1
    for _ in range(50):
        m=rng.randrange(1,7);dim=rng.randrange(1,6);raw=[tuple(tuple(Q(rng.randrange(3))for j in range(dim))for i in range(m))for h in range(2)]
        h1=rng.randrange(m);held=(((h1,)if rng.randrange(2)else ()),())
        L=tuple(i for i in range(m)if i not in held[0]);pr=[ind(raw[h][i]for i in held[h])for h in range(2)]
        caps=tuple(rng.randrange(pr[h],dim+1)for h in range(2));O,D=capped_union(L,raw,held,caps)
        best=0
        for f in product((-1,0,1),repeat=len(L)):
            if all(ind(raw[h][i]for i in (*held[h],*(i for i,m in zip(L,f)if m==h)))==pr[h]+f.count(h)<=caps[h]for h in range(2)):
                best=max(best,len(f)-f.count(-1))
        assert len(O)==best,(len(O),best);audits+=1
    return dict(graph_fits=exact,exact_selected_slots=slots,brute_union_audits=audits,worst_attempt=worst)

if __name__=='__main__':print(json.dumps(fixture(),sort_keys=True))
