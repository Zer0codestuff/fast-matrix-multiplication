#!/usr/bin/env python3
"""Incidence-linear native lifts, local orbit counts, and sharp scalar Borel factors."""
from itertools import product
from collections import Counter
import argparse,json
from transvection_test import F
from full_linear_test import native,build,norm,ip,lines
def coords(ds):
    c=[];start=0
    for d in ds:c.append(tuple(range(start,start+d)));start+=d
    return c
def closure(b,covers):
    P=[[int(i==j) for j in range(b)] for i in range(b)]
    for i,j in covers:P[i][j]=1
    for k in range(b):
        for i,j in product(range(b),repeat=2):P[i][j]|=P[i][k]&P[k][j]
    assert all(not(P[i][j] and P[j][i]) for i in range(b) for j in range(i))
    return P
def lift(F,ds,P):
    C=coords(ds);n=sum(ds);out=[]
    for i,d in enumerate(ds):
        low=tuple(a for j in range(len(ds)) if j!=i and P[j][i] for a in C[j])
        high=tuple(a for j in range(len(ds)) if j!=i and P[i][j] for a in C[j])
        T=[((1,),(1,),1)] if d==1 else build(F,d)
        for u,v,a in T:
            if low or high:base=next(t for t in range(1,F.q) if F.s(t,a))
            for x,y in product(product(range(F.q),repeat=len(low)),product(range(F.q),repeat=len(high))):
                U=[0]*n;V=[0]*n
                for j,k in zip(C[i],u):U[j]=k
                for j,k in zip(C[i],v):V[j]=k
                for j,k in zip(low,x):U[j]=k
                for j,k in zip(high,y):V[j]=k
                w=a if not low and not high else F.s(base,a) if not any(x+y) else base
                out.append((tuple(U),tuple(V),w))
    return out
def act(F,uv,i,j,t):
    a,b=list(uv[0]),list(uv[1])
    if i==j:
        a[i]=F.m(a[i],t);b[i]=F.m(b[i],F.inv(t))
    else:
        a[i]=F.s(a[i],F.m(t,a[j]));b[j]=F.s(b[j],F.N[F.m(t,b[i])])
    return norm(F,a),norm(F,b)
def gens(F,ds,P):
    I=[i for i,d in enumerate(ds) for _ in range(d)];n=len(I)
    return [(i,j,t) for i,j in product(range(n),repeat=2) if P[I[i]][I[j]]
            for t in range(1,F.q) if i!=j or t!=1]
def check(F,ds,P,T):
    n=sum(ds);S={(norm(F,u),norm(F,v)) for u,v,w in T}
    assert len(S)==len(T) and all(w for u,v,w in T)
    for i,j in product(range(n),repeat=2):
        assert F.s(*(F.m(u[i],v[j],w) for u,v,w in T))==int(i==j)
    G=gens(F,ds,P)
    for i,j,t in G:assert {act(F,s,i,j,t) for s in S}==S
    return dict(q=F.q,n=n,products=len(T),equations=n*n,group_generators=len(G),full_nonzero=True)
def orbits(F,n,G):
    L=lines(F,n);unused=set(product(L,repeat=2))
    while unused:
        s=min(unused);seen={s};todo=[s]
        while todo:
            s=todo.pop()
            for i,j,t in G:
                x=act(F,s,i,j,t)
                if x not in seen:seen.add(x);todo.append(x)
        assert seen<=unused;unused-=seen
        yield seen
def local(F,a,d,b):
    n=a+d+b;q=F.q
    G=[(i,j,t) for i,j in product(range(n),repeat=2) for t in range(1,q)
       if ((a<=i<a+d and a<=j<a+d) or (i<a and j>=a) or (a<=i<a+d<=j)) and (i!=j or t!=1)]
    H=Counter();counts=0
    for B in orbits(F,n,G):
        counts+=1
        for u,v in B:
            ui=u[a:a+d];vi=v[a:a+d]
            if not any(ui) or not any(vi):continue
            plus,minus=bool(any(u[a+d:])),bool(any(v[:a]))
            typ=(int(plus),int(minus))
            L0=(q**d-1)*(q**(d-1)-1)//(q-1)**2
            L1=(q**d-1)*q**(d-1)//(q-1)
            low=q**(a+b+2*d-1) if plus and minus else q**(a+b)*(L1 if plus or minus or ip(F,ui,vi) else L0)
            assert len(B)>=low
            H[typ,len(B),low]+=1
    return dict(q=q,sizes=(a,d,b),orbits=counts,checked_pair_types=[(*k,v) for k,v in sorted(H.items())])
def mom(F,w):
    return tuple(F.s(*(F.m(a,F.pow(t,i)) for t,a in enumerate(w))) for i in range(3))
def edge(F,n,b,weights,contexts):
    a=b+1;q=F.q;out=[]
    for t,w in enumerate(weights):
        if contexts:base=next(s for s in range(1,q) if F.s(s,w))
        for x,y in product(product(range(q),repeat=b),product(range(q),repeat=n-a-1)):
            u=x+(t,1)+(0,)*(n-a-1)
            v=(0,)*b+(1,F.N[t])+y
            coeff=(F.s(base,w) if not any(x+y) else base) if contexts else w
            assert coeff
            out.append((u,v,coeff))
    return out
def single(F,n,b):
    out=[]
    for x,y in product(product(range(F.q),repeat=b),product(range(F.q),repeat=n-b-1)):
        a=1 if F.p!=2 else 2
        w=F.s(a,1) if not any(x+y) else a
        out.append((x+(1,)+(0,)*(n-b-1),(0,)*b+(1,)+y,w))
    return out
def borel(F,n):
    p,q=F.p,F.q
    if n==2 and q==2:
        T=[((1,1),(1,0),1),((0,1),(1,1),1)];goal=2
    elif n==2 and q==4:
        w=[F.s(2,t,F.pow(t,2)) for t in range(q)]
        assert mom(F,w)==(0,1,1)
        T=edge(F,n,0,w,False)+[((1,0),(0,1),1)];goal=5
    elif n==2 and p==2:
        w=None
        for a,b in product(range(q),repeat=2):
            z=[F.s(a,F.m(b,t),F.pow(t,q-2)) for t in range(q)]
            if all(z):w=z;break
        assert w and mom(F,w)==(0,1,0)
        T=edge(F,n,0,w,False);goal=q
    else:
        w=None
        for W in product(range(q),repeat=3):
            z=list(W)+(q-3)*[0]
            if mom(F,z)==(0,1,0):w=z;break
        T=[];a=0
        while a+p<=n:
            for j in range(1,p):
                T+=edge(F,n,a+j-1,[F.m(j,x) for x in w],True)
            a+=p
        for j in range(a,n):T+=single(F,n,j)
        goal=(n-n//p)*q**(n-1)
    assert len(T)==goal
    P=closure(n,[(i,i+1) for i in range(n-1)])
    return check(F,[1]*n,P,T),T
def binary_rectangle():
    F0=F(2);G=[(0,1,1),(0,2,1)];counts=Counter()
    for B in orbits(F0,3,G):
        for i,j in product((1,2),range(3)):
            assert sum(u[i]*v[j] for u,v in B)%2==0
        counts[len(B)]+=1
    return dict(q=2,n=3,columns_killed=6,orbit_lengths=counts)
if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--factors',action='store_true');opt=A.parse_args()
    F3=F(3);F4=F(2,(1,1,1));F8=F(2,(1,1,0,1));F5=F(5)
    if opt.factors:
        m,T=borel(F3,3);print(json.dumps(dict(metadata=m,factors=T),indent=2))
    else:
        L=[]
        for F0,ds,rel in ((F3,(1,1,1),((0,1),(1,2))),(F3,(1,1,1,1),((0,1),(0,2),(1,3),(2,3))),
                           (F3,(1,1,1,1,1),((0,1),(0,2),(0,3),(0,4))),
                           (F3,(1,2,1),((0,1),(1,2))), (F4,(1,1,1),((0,1),(0,2)))):
            P=closure(len(ds),rel);T=lift(F0,ds,P);m=check(F0,ds,P,T)
            m['block_sizes']=ds;m['comparability_matrix']=P;L.append(m)
        print(json.dumps(dict(lifted=L,local_orbits=[local(F3,1,1,1),local(F3,1,2,1)],
            scalar_borel=[borel(F0,n)[0] for F0,n in ((F(2),2),(F3,2),(F4,2),(F8,2),(F3,3),(F3,4),(F4,4),(F5,5))],
            binary_rectangle=binary_rectangle()),indent=2))
