#!/usr/bin/env python3
"""Exact native-field line-pair optima and nonsplit quadratic examples."""
from itertools import product
from collections import Counter
import argparse,json
from transvection_test import F
def lines(F,n):
    return [tuple([0]*i+[1]+list(z)) for i in range(n) for z in product(range(F.q),repeat=n-i-1)]
def first(v):return next(i for i,x in enumerate(v) if x)
def norm(F,v):
    a=F.inv(v[first(v)])
    return tuple(F.m(x,a) for x in v)
def e(n,i):return tuple(int(i==j) for j in range(n))
def ip(F,u,v):return F.s(*(F.m(x,y) for x,y in zip(u,v)))
def iv(F,u,v):return tuple(F.s(x,y) for x,y in zip(u,v))
def mv(F,u,s):return tuple(F.m(x,s) for x in u)
def dyad(F,u,v):return tuple(F.m(x,y) for x in u for y in v)

F33=(
 ((1,0,0),(0,2,1)),((1,0,1),(0,1,0)),((1,0,2),(1,0,1)),
 ((1,1,0),(2,1,2)),((1,1,1),(1,2,0)),((1,1,2),(0,1,1)),
 ((1,2,0),(0,0,1)),((1,2,1),(0,1,1)),((1,2,2),(0,1,2)),
 ((0,1,0),(0,0,1)),((0,1,1),(0,1,2)),((0,1,2),(0,1,1)),((0,0,1),(0,1,0)))
def zero_weight(F,d):
    L=lines(F,d);Z=dict.fromkeys(L,1);u=e(d,0);v=e(d,d-1);q=F.q
    if q!=3:
        t=next(t for t in range(1,q) if t not in (1,F.N[1]))
        delta=F.N[F.inv(t)]
        Z[iv(F,u,mv(F,v,t))]=F.s(1,delta);Z[u]=F.s(1,F.N[delta])
    else:
        z=e(d,d-2)
        for t in (u,iv(F,u,z),iv(F,u,mv(F,iv(F,v,z),F.N[1]))):Z[t]=2
    assert all(Z.values())
    assert all(F.s(*(F.m(a,v[i]) for v,a in Z.items()))==0 for i in range(d))
    return Z
def target_rows(F,n):
    # I=Σ_i (E_ii-E_nn); group the three incident summands for each i by image.
    U=lines(F,n);W={u:(0,)*n for u in U}
    for i in range(n-1):
        a,b=e(n,i),e(n,n-1)
        for u,w in ((iv(F,a,b),iv(F,a,mv(F,b,F.N[1]))),(a,b),(b,mv(F,a,F.N[1]))):
            W[u]=iv(F,W[u],w)
    return W
def fiber(F,u,w,Z):
    p=first(u);d=len(u)-1
    def lift(v):
        b=list(v);b.insert(p,0)
        b[p]=F.N[ip(F,u,b)]
        return tuple(b)
    wf=w[:p]+w[p+1:]
    if Z is None:
        cand=[lift(v) for v in lines(F,d)]
        for weights in product(range(1,F.q),repeat=len(cand)):
            if tuple(F.s(*(F.m(v[j],a) for v,a in zip(cand,weights))) for j in range(d+1))==w:break
        else:raise ValueError((u,w))
        return [(u,v,a) for v,a in zip(cand,weights)]
    Z=Z.copy()
    if any(wf):
        s=wf[first(wf)];wv=norm(F,wf)
        a=next(a for a in range(1,F.q) if F.s(F.m(a,Z[wv]),s))
        Z={v:F.m(wt,a) for v,wt in Z.items()}
        Z[wv]=F.s(Z[wv],s)
    return [(u,lift(v),a) for v,a in Z.items()]
def incident_two(F):
    q=F.q
    if q==2:weights=[1,1]
    elif q==4:weights=[F.s(2,t,F.pow(t,2)) for t in range(q)]
    else:
        for a,b in product(range(q),repeat=2):
            weights=[F.s(a,F.m(b,t),F.pow(t,q-2),F.pow(t,q-3)) for t in range(q)]
            if all(weights):break
        else:raise ValueError(q)
    return [((1,t),(t,1),a) for t,a in enumerate(weights)]+[((0,1),(1,0),1)]
def build(F,n):
    q,p=F.q,F.p;U=lines(F,n)
    if n%p:
        terms=[];wt=1 if p!=2 else 2
        for u in U:
            i=first(u)
            for free in product(range(q),repeat=n-1):
                v=list(free);v.insert(i,0);v[i]=F.s(1,F.N[ip(F,u,v)])
                terms.append((u,tuple(v),F.s(wt,1) if u==tuple(v) and sum(u)==1 else wt))
        return terms
    if n==2:return incident_two(F)
    if q==3 and n==3:W=dict(F33);Z=None
    else:W=target_rows(F,n);Z=zero_weight(F,n-1)
    return [t for u,w in W.items() for t in fiber(F,u,w,Z)]
def native(F,n,check_actions=True):
    T=build(F,n);q,p=F.q,F.p
    expected=(q**n-1)*q**(n-1)//(q-1) if n%p else (q**n-1)*(q**(n-1)-1)//(q-1)**2
    assert len(T)==expected
    S={(norm(F,u),norm(F,v)) for u,v,a in T};assert len(S)==len(T)
    assert all(a and bool(ip(F,u,v))==bool(n%p) for u,v,a in T)
    for i,j in product(range(n),repeat=2):
        got=F.s(*(F.m(u[i],v[j],a) for u,v,a in T))
        assert got==int(i==j)
    actions=0
    if check_actions:
        for i,j in product(range(n),repeat=2):
            if i==j:continue
            for b in range(1,q):
                B=set()
                for u,v in S:
                    a=list(u);z=list(v);a[i]=F.s(a[i],F.m(b,u[j]));z[j]=F.s(z[j],F.N[F.m(b,v[i])])
                    B.add((norm(F,a),norm(F,z)))
                assert B==S;actions+=1
        for i in range(n):
            for b in range(1,q):
                B=set()
                for u,v in S:
                    a=list(u);z=list(v);a[i]=F.m(b,u[i]);z[i]=F.m(F.inv(b),v[i])
                    B.add((norm(F,a),norm(F,z)))
                assert B==S;actions+=1
    return dict(q=q,n=n,products=len(T),type='incident' if n%p==0 else 'nonincident',
                equations=n*n,generator_checks=actions,weights=dict(sorted(Counter(a for u,v,a in T).items())))
def nonsplit(F):
    q=F.p;f=F.f;x=q;xs=F.pow(x,q);assert xs!=x
    # Multiplication by z in basis (1,z).
    Z=(0,(q-f[0])%q,1,(q-f[1])%q);I=(1,0,0,1)
    def mv(A,B):
        return tuple(F.s(F.m(A[2*i],B[j]),F.m(A[2*i+1],B[2+j])) for i,j in product(range(2),repeat=2))
    def diff(A,B):return tuple(F.s(a,F.N[b]) for a,b in zip(A,B))
    def sc(A,a):return tuple(F.m(x,a) for x in A)
    P=sc(diff(Z,sc(I,xs)),F.inv(F.s(x,F.N[xs])))
    assert mv(P,P)==P and P not in (I,(0,)*4)
    B=[]
    for a,b,c,d in product(range(q),repeat=4):
        det=(a*d-b*c)%q
        if not det:continue
        L=(a,b,c,d);R=sc((d,(-b)%q,(-c)%q,a),pow(det,-1,q));assert mv(L,R)==I
        B.append((L,R))
    S={mv(mv(L,P),R) for L,R in B};assert len(S)==q*(q-1)
    W={};unused=S.copy()
    while unused:
        P=min(unused);Q=diff(I,P);assert Q!=P and Q in unused
        unused-={P,Q};W[P]=W[Q]=1
    if q!=2:
        P=min(S);W[P]=W[diff(I,P)]=2
    assert [F.s(*(F.m(a,M[i]) for M,a in W.items())) for i in range(4)]==list(I)
    assert all(set(mv(mv(L,P),R) for P in S)==S for L,R in B)
    return dict(q=q,extension=F.q,products=len(W),group_actions=len(B),equations=4,
                certificate=[dict(dyad=M,weight=W[M]) for M in sorted(W)])
def fields():
    return {2:F(2),3:F(3),4:F(2,(1,1,1)),5:F(5),7:F(7),8:F(2,(1,1,0,1)),9:F(3,(1,0,1))}
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--factors',nargs=2,type=int,metavar=('Q','N'));o=P.parse_args()
    Fs=fields()
    if o.factors:
        q,n=o.factors;F=Fs[q];print(json.dumps(dict(metadata=native(F,n),factors=build(F,n)),indent=2))
    else:
        out=[native(Fs[q],n) for q,n in [(2,2),(3,2),(3,3),(3,4),(4,2),(4,3),(4,4),(5,2),(7,2),(8,2),(9,2),(9,3)]]
        thin=[]
        for q,n in [(3,6),(5,5)]:
            FF=Fs[q];W=target_rows(FF,n);zero_weight(FF,n-1)
            assert all(ip(FF,u,w)==0 for u,w in W.items())
            assert [FF.s(*(FF.m(u[i],w[j]) for u,w in W.items())) for i,j in product(range(n),repeat=2)]==[int(i==j) for i,j in product(range(n),repeat=2)]
            thin.append(dict(q=q,n=n,verified_image_fibers=len(W)))
        print(json.dumps(dict(native=out,compact=thin,nonsplit=[nonsplit(F) for F in (Fs[4],Fs[9],F(5,(2,0,1)))]),indent=2))
