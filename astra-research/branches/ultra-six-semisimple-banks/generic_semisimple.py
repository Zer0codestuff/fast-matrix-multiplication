#!/usr/bin/env python3
"""Exact decision and checked fitting on an arbitrary fixed semisimple orbit."""
from generic_bank import *


def jets(f,n):
    n0=sum(map(len,f));F=[Factor(u)for u in f];E=[];p=(Q(1),)
    for K in F:
        p=polyproduct(p,(*K.p,Q(1)));J=K.theta_powers(n0)
        E.append(tuple(tuple(J[k][r]if i==j else Q(0)for i,k in product(range(n),range(n0)))for j,r in product(range(n),range(K.g))))
    assert ind(v for X in E for v in X)==n*n0
    return tuple(E),p[:-1]


def prepare_generic(f,n,m,A,C):
    assert len(f)==len(m)and len(set(f))==len(f) and all(j>=0 for j in m)
    q=tuple(len(h)*i for h,i in zip(f,m));assert sum(q)==n
    g=sum(map(len,f));E,p=jets(f,n);U=subspace(A);d=len(U)
    if d>n:return None,'A exceeds total capacity'
    W=tuple(null(C,n*g));Y=tuple(tuple(tuple(dot(v,x)for x in U)+(Q(0),)*(n-d)for v in H)+tuple(tuple(Q(k==j)for k in range(n))for j in range(d,n))for H in E)
    J=tuple(tuple(tuple(dot(v,x)for x in W)for v in H)for H in E)
    X,b=qintersection(Y,q)
    if X is None:return None,('A',b)
    X,c=qintersection(J,q)
    if X is None:return None,('C',c)
    return (p,d,n*g-len(W),Y,J),None


def choose_fit(f,n,m,blocks,chosen,rng,attempts=25):
    g=sum(map(len,f));T0=pqbasis(f,m,n);d=len(blocks[0][0][1]);R=[]
    for h in range(2):
        if em.dense_rank(blocks[h],n*g,d,chosen[h]) is None:return None,'raw right side inconsistent'
        R.append([blocks[h][i][0]for i in chosen[h]])
    X,e=prepare_generic(f,n,m,*R)
    if X is None:return None,e
    p,r,s,_,_=X;span=8*(n*(1+n+n*g)+1)
    for k in range(attempts):
        T=full_conjugate(T0,rng,span)
        if T is None:continue
        A,B,C=basis_graph(T,p,n);G=(A,C);S=[]
        for h in range(2):
            V=[(tuple(dot(x,b)for b in G[h]),y)for x,y in blocks[h]]
            if ind(V[i][0]for i in chosen[h])!=(r,s)[h]:break
            M=em.dense_rank(V,len(G[h]),d,chosen[h]);assert M is not None
            assert all(tuple(dot(V[i][0],x)for x in M)==V[i][1]for i in chosen[h]);S.append(M)
        else:return (T,G,S),dict(attempt=k+1,raw_ranks=[r,s])
    return None,'sampling cap, not an obstruction'


def brute(f,n,m,A,C):
    G,p=jets(f,n);U=subspace(A);d=len(U);W=tuple(null(C,n*len(p)));D=len(f)
    for d0 in range(D+1):
        for J in combinations(range(D),d0):
            c=sum(len(f[j])*m[j]for j in J);I=set(J)
            if d-ind(tuple(dot(u,v)for u in U)for j,H in enumerate(G)if j not in I for v in H)>c:return False
            if ind(tuple(dot(w,v)for w in W)for j in J for v in G[j])<c:return False
    return True


def fixture():
    rng=random.Random(222192);good=0;bad=0;audits=0;worst=0
    for f,m in [(((0,),(-1,)),(2,2)),(((0,),(-2,0)),(2,2)),(((0,),(-2,0),(-2,0,0)),(1,1,1)),(((0,),(-2,0),(-2,0,0)),(0,0,2)),(((0,),(-2,0),(-2,0,0)),(3,0,1))]:
        f=tuple(tuple(map(Q,u))for u in f);g=sum(map(len,f));n=sum(len(u)*k for u,k in zip(f,m));G,p=jets(f,n);T=pqbasis(f,m,n);E,_,F=basis_graph(T,p,n)
        def row(k):return tuple(Q(rng.randrange(-2,3))for i in range(k))
        def artificial(V,dim):
            Y=[row(n*g)for j in range(dim)];X=[tuple(dot(x,y)for y in V)for x in Y];L=[];P=[]
            for i,x in enumerate(X):
                if ind((*P,x))>len(P):P.append(x);L.append(Y[i])
            return L
        for i in range(7):
            A=artificial(E,n-(i%3));C=artificial(F,n*(g-1)-(i%5));rhs=[row(n*g)for _ in range(3)]
            blocks=tuple([ (v,tuple(dot(v,z)for z in rhs))for v in Q0]for Q0 in (A,C));chosen=tuple(tuple(range(len(b)))for b in blocks)
            X,Y=choose_fit(f,n,m,blocks,chosen,rng);assert X is not None,(n,g,m,Y)
            good+=1;worst=max(worst,Y['attempt']);
        # Every active factor-rule capacity is exact: overfill a single factor's C support.
        for j,k in enumerate(m):
            if not k:continue
            v=len(G[j])-len(f[j])*k
            assert 0<=v<len(G[j]);X,Y=prepare_generic(f,n,m,[],G[j][:v+1]);assert X is None
            bad+=1
        for i in range(8):
            A=[row(n*g)for j in range(rng.randrange(n+2))];C=[row(n*g)for j in range(rng.randrange(n*(g-1)+2))]
            if i%2==0:A+=list(G[i%len(G)][:i%4]);C+=list(G[(i+1)%len(G)][:i%4])
            X,Y=prepare_generic(f,n,m,A,C);assert (X is not None)==brute(f,n,m,A,C),(n,g,m,i,Y);audits+=1
    return dict(graph_fits=good,capacity_obstructions=bad,all_subset_audits=audits,worst_attempt=worst)

if __name__=='__main__':print(json.dumps(fixture(),sort_keys=True))
