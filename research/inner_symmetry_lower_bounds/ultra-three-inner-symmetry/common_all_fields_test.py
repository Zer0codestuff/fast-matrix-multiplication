#!/usr/bin/env python3
"""All-characteristic common conjugation: kernel, graph, weights and lower replay."""
from itertools import product,permutations,combinations
from collections import Counter
import json
from transvection_test import F
def e(n,i):return tuple(int(j==i) for j in range(n))
def vec(F,a,b,t=1):return tuple(F.s(x,F.m(t,y)) for x,y in zip(a,b))
def add(F,T,S,a=1):
    for k,b in S.items():
        d=F.s(T.get(k,0),F.m(a,b))
        if d:T[k]=d
        elif k in T:del T[k]
    return T
def xyz(F,U):
    return {i:F.m(*(U[k][j] for k,j in enumerate(i))) for i in product(*(tuple(j for j,x in enumerate(v) if x) for v in U))}
def kernel(F,n,u):
    if len(set(u))<3:return {u:1},1
    V={};A=list(u);pieces=0;s=1
    while A!=sorted(A):
        j=next(j for j in range(2) if A[j]>A[j+1])
        a,b=A[j:j+2]
        S=[e(n,i) for i in A];w=vec(F,S[j],S[j+1]);S[j]=S[j+1]=w
        add(F,V,xyz(F,S),s)
        for k in (a,b):
            S[j]=S[j+1]=e(n,k)
            add(F,V,xyz(F,S),F.N[s])
        A[j],A[j+1]=A[j+1],A[j];s=F.N[s];pieces+=3
    assert V==add(F,{u:1},{tuple(A):1},F.N[s])
    return V,pieces
def double_kernel(F,n):
    T={}
    for i,j,k in product(range(n),repeat=3):
        add(F,T,{((i,j,k),(j,k,i)):1});add(F,T,{((i,j,k),(j,i,k)):1})
    H={};nparts=0
    for (r,c),a in T.items():
        rr,rn=kernel(F,n,r);cc,cn=kernel(F,n,c);nparts+=rn*cn
        add(F,H,{(u,v):F.m(x,y) for (u,x),(v,y) in product(rr.items(),cc.items())},a)
    assert H==T
    return dict(q=F.q,n=n,coefficients=n**6,two_plane_basis_pairs=nparts)
def coeffweights(F,d):
    B=list(range(d+1))
    return [(t,F.inv(F.m(*(F.s(t,F.N[s]) for s in B if s!=t)))) for t in B]
def graph_test(F):
    E=[e(4,i) for i in range(4)]
    cases=[]
    for rank,W in ((0,(E[2],E[3])),(1,(E[0],E[2])),(2,(E[0],E[1]))):
        steps=0
        for seq in product((0,1),repeat=3):
            out={}
            if rank==2 or rank==1 and max(seq)==0:
                blocks=[(W if rank==2 else (W[0],E[1]),seq,1)]
            elif rank==1 and min(seq)==0:
                blocks=[((W[0],vec(F,E[1],W[1],t)),seq,a) for t,a in coeffweights(F,sum(seq))]
            elif rank==0 and min(seq)==0 and max(seq)==1:
                blocks=[((vec(F,E[0],W[0],s),vec(F,E[1],W[1],t)),seq,F.m(a,b))
                        for (s,a),(t,b) in product(coeffweights(F,3-sum(seq)),coeffweights(F,sum(seq)))]
            else:
                v=W[seq[0]]
                blocks=[((vec(F,E[0],v,s),vec(F,E[1],v,t)),(0,0,1),F.m(a,b))
                        for (s,a),(t,b) in product(coeffweights(F,2),coeffweights(F,1))]
            for (u,v),z,c in blocks:
                assert F.s(F.m(u[0],v[1]),F.N[F.m(u[1],v[0])])
                V=(u,v);add(F,out,xyz(F,[V[j] for j in z]),c);steps+=1
            assert out==xyz(F,[W[j] for j in seq])
        cases.append(dict(original_pairing_rank=rank,pure_triples=8,nondegenerate_graph_terms=steps))
    return dict(q=F.q,cases=cases)
def det(F,x):return F.s(F.m(x[0],x[3]),F.N[F.m(x[1],x[2])])
def prim(F,x):
    a=F.inv(next(v for v in x if v));return tuple(F.m(a,v) for v in x)
def weights_test(F):
    q,p=F.q,F.p
    B=[(1,0,0,1),(1,0,0,F.N[1]),(0,1,1,0),(0,1,F.N[1],0)] if q==3 else [(1,0,0,1),(2,0,0,1),(1,1,0,1),(1,0,1,1)]
    inv={prim(F,x) for x in product(range(q),repeat=4) if det(F,x)}
    L=[];hits={};unused=set(inv);BB=[prim(F,v) for v in B]
    while unused:
        a,b,c,d=min(unused)
        orb=[(F.s(a,F.m(t,c)),F.s(b,F.m(t,d)),c,d) for t in range(q)]
        reps={prim(F,x) for x in orb};assert len(reps)==q and reps<=unused
        unused-=reps
        for k,r in enumerate(orb):
            s=prim(F,r)
            if s in BB:
                j=BB.index(s)
                scale=F.m(next(v for v in B[j] if v),F.inv(next(v for v in r if v)))
                assert tuple(F.m(x,scale) for x in r)==B[j]
                hits[j]=(len(L),k,scale)
        assert not any(F.s(*col) for col in zip(*orb))
        L.append(orb)
    assert len(hits)==4
    peak=max(Counter(i for i,j,s in hits.values()).values());assert peak<q-1
    targets=0
    for alpha in product(range(q),repeat=4):
        desired=tuple(F.s(*(F.m(a,b[k]) for a,b in zip(alpha,B))) for k in range(4))
        updates={i:{} for i in range(len(L))}
        for j,(i,t,s) in hits.items():updates[i][t]=F.m(alpha[j],s)
        accum=[0]*4
        for i,orb in enumerate(L):
            v=updates[i];base=next(k for k in range(1,q) if all(F.s(k,x) for x in v.values()))
            for t,M in enumerate(orb):
                r=F.s(base,v.get(t,0));assert r
                for a0,x in enumerate(M):accum[a0]=F.s(accum[a0],F.m(r,x))
        assert tuple(accum)==desired
        targets+=1
    assert len({tuple(F.s(*(F.m(a,b[k]) for a,b in zip(alpha,B))) for k in range(4))
                for alpha in product(range(q),repeat=4)})==q**4
    return dict(q=q,shear_fibers=len(L),max_basis_weights_per_fiber=peak,targets=targets)
def lower_chart(p,n):
    L=[];U=set()
    for J in combinations(range(n),3):
        for r,c in product(permutations(J),repeat=2):
            keys=[('r',r),('c',c)]
            for j in range(3):
                if r[j]==c[j]:keys.append(('s',j,r[:j]+r[j+1:],c[:j]+c[j+1:]))
            U.update(keys);L.append((keys,int(c==(r[1],r[2],r[0]))))
    idx={v:i for i,v in enumerate(sorted(U))};D={};bad=False
    for keys,b in L:
        x=[0]*(len(U)+1);x[-1]=b
        for z in keys:x[idx[z]]=1
        for i,a0 in enumerate(x):
            a=x[i]
            if not a:continue
            if i==len(U):bad=True;break
            if i in D:x=[(y-a*z)%p for y,z in zip(x,D[i])]
            else:D[i]=[y*pow(a,-1,p)%p for y in x];break
        if bad:break
    return dict(p=p,n=n,coefficients=len(L),variables=len(U),inconsistent=bad)
if __name__=='__main__':
    fields=[F(3),F(2,(1,1,1)),F(5),F(7)]
    chart=[lower_chart(p,n) for p,n in ((2,3),(3,3),(3,4),(5,3),(7,4))]
    assert [a['inconsistent'] for a in chart]==[True,False,True,True,True]
    print(json.dumps(dict(kernels=[double_kernel(F0,n) for F0 in fields for n in (3,4)],
                          graphs=[graph_test(F0) for F0 in fields],weights=[weights_test(F0) for F0 in fields],
                          scalar_chart_obstructions=chart),indent=2))
