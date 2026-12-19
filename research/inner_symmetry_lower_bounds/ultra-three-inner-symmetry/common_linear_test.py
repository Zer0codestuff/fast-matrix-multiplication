#!/usr/bin/env python3
"""Exact sparse local-span and full nonzero finite-field weight replay."""
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from math import factorial,prod
import json
def add(T,S,p,c=1):
    for q,a in S.items():
        w=(T.get(q,0)+c*a)%p
        if w:T[q]=w
        elif q in T:del T[q]
    return T
def mulscalar(S,c,p):return add({},S,p,c)
def flat(n,X):
    return {i*n+j:x for (i,j),x in X.items() if x}
def unit(m,j):return tuple(int(i==j) for i in range(m))
def E(i,j):return {(i,j):1}
def H(i,j,p):return add(E(i,i),E(j,j),p,-1)
def tens(X,Y,Z,p):
    return {(i,j,k):a*b*c%p for (i,a),(j,b),(k,c) in product(X.items(),Y.items(),Z.items()) if a*b*c%p}
def wedge(X,Y,Z,p):
    out={}
    for (i,a),(j,b),(k,c) in product(X.items(),Y.items(),Z.items()):
        s=(i,j,k)
        if len(set(s))<3:continue
        eps=(-1)**((i>j)+(i>k)+(j>k))
        add(out,{tuple(sorted(s)):a*b*c*eps},p)
    return out
def antisym(W,p):
    out={}
    for s,a in W.items():
        i,j,k=s
        for perm in ((i,j,k),(j,k,i),(k,i,j)):add(out,{perm:a},p)
        for perm in ((j,i,k),(i,k,j),(k,j,i)):add(out,{perm:-a},p)
    return out
def cj(X,N,t,p):
    i,j=N;out=X.copy()
    for (a,b),c in X.items():
        if j==a:add(out,{(i,b):t*c},p)
        if i==b:add(out,{(a,j):-t*c},p)
        if j==a and i==b:add(out,{(i,j):-t*t*c},p)
    return out
def act(W,n,N,t,p):
    out={}
    for zs,b in W.items():
        v=[flat(n,cj(E(*divmod(i,n)),N,t,p)) for i in zs]
        add(out,wedge(*v,p),p,b)
    return out
def deriv(W,n,N,p):
    out={}
    for t in range(4):
        den=1;poly=[1]
        for s in range(4):
            if s==t:continue
            u=[0]*(len(poly)+1)
            for i,v in enumerate(poly):u[i]-=s*v;u[i+1]+=v
            poly=u;den=den*(t-s)%p
        add(out,act(W,n,N,t,p),p,poly[1]*pow(den,-1,p))
    return out
def cartan(F,n,i,j,p):
    return wedge(flat(n,F),flat(n,E(i,j)),flat(n,E(j,i)),p)
def cycle(n,i,j,k,p):
    e=lambda a,b:flat(n,E(a,b))
    return add(wedge(e(i,j),e(j,k),e(k,i),p),wedge(e(i,k),e(k,j),e(j,i),p),p)
def polarization(v,n,p):
    m=prod(factorial(k) for k in Counter(v).values())
    polys=[]
    for mask in range(1,8):
        u=tuple(sum(a==j and ((mask>>i)&1) for i,a in enumerate(v)) for j in range(n))
        d=(-1)**(3-mask.bit_count())*pow(m,-1,p)%p
        polys.append((u,d))
    return m,polys
def symmetric(n,p):
    S={};parts=0
    for v in combinations_with_replacement(range(n),3):
        m,P=polarization(v,n,p)
        for (u,a),(w,b) in product(P,repeat=2):
            X={n*i+j:u[i]*w[j]%p for i,j in product(range(n),repeat=2) if u[i] and w[j]}
            add(S,tens(X,X,X,p),p,m*a*b);parts+=1
    return S,parts
def test_tensor(n,p):
    Id={n*i+i:1 for i in range(n)}
    T={(n*i+j,n*j+k,n*k+i):1 for i,j,k in product(range(n),repeat=3)}
    R={(a,c,b):x for (a,b,c),x in T.items()}
    swaps=tens(Id,Id,Id,p)
    for i,j in product(range(n),repeat=2):
        X=flat(n,E(i,j));Y=flat(n,E(j,i))
        for a,b,c in ((X,Y,Id),(X,Id,Y),(Id,X,Y)):add(swaps,tens(a,b,c,p),p)
    S,pol=symmetric(n,p);Sym=add(S,swaps,p,-1)
    assert Sym==add(T.copy(),R,p)
    Al={};f=lambda i,j:cartan(H(i,j,p),n,i,j,p)
    for i,j in combinations(range(n),2):add(Al,f(i,j),p)
    Ds=0
    for i,j,k in combinations(range(n),3):
        C=cycle(n,i,j,k,p);Dsum={}
        for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
            B=deriv(deriv(f(a,b),n,(c,a),p),n,(a,c),p)
            expect=f(a,b)
            add(expect,cartan(H(a,c,p),n,a,b,p),p)
            add(expect,cartan(H(b,a,p),n,b,c,p),p,-1)
            add(expect,C,p,-1);assert B==expect
            add(Dsum,f(a,b),p);add(Dsum,B,p,-1);Ds+=1
        assert mulscalar(Dsum,pow(3,-1,p),p)==C
        add(Al,Dsum,p,pow(3,-1,p))
    axis=antisym(Al,p)
    assert axis==add(T.copy(),R,p,-1)
    assert mulscalar(add(Sym,axis,p),pow(2,-1,p),p)==T
    return dict(p=p,n=n,coefficients=n**6,cartan_double_derivatives=Ds,rank_one_polarization_parts=pol)
def determinant(M,p):return (M[0]*M[3]-M[1]*M[2])%p
def prim(M,p):
    a=pow(next(x for x in M if x),-1,p)
    return tuple(x*a%p for x in M)
def test_filler(p):
    B=[(1,0,0,1),(1,0,0,p-1),(0,1,1,0),(0,1,p-1,0)]
    invertible={prim(x,p) for x in product(range(p),repeat=4) if determinant(x,p)}
    L=[];hits={}
    unused=set(invertible)
    while unused:
        a,b,c,d=min(unused)
        orb=[((a+t*c)%p,(b+t*d)%p,c,d) for t in range(p)]
        reps={prim(x,p) for x in orb};assert len(reps)==p and reps<=unused
        unused-=reps
        for k,r in enumerate(orb):
            s=prim(r,p)
            if s in B:hits[B.index(s)]=(len(L),k,pow(next(v for v in r if v),-1,p))
        assert not any(sum(col)%p for col in zip(*orb))
        L.append(orb)
    assert len(hits)==4 and max(Counter(i for i,j,s in hits.values()).values())<=2
    checks=0;h=pow(2,-1,p)
    for a,b,c,d in product(range(p),repeat=4):
        alpha=((a+d)*h%p,(a-d)*h%p,(b+c)*h%p,(b-c)*h%p)
        updates={i:{} for i in range(len(L))}
        for j,(i,t,s) in hits.items():updates[i][t]=alpha[j]*s%p
        accum=[0]*4
        for i,orb in enumerate(L):
            v=updates[i];base=next(k for k in range(1,p) if all((k+x)%p for x in v.values()))
            for t,M in enumerate(orb):
                r=(base+v.get(t,0))%p;assert r
                for a0,x in enumerate(M):accum[a0]=(accum[a0]+r*x)%p
        assert tuple(accum)==(a,b,c,d)
        checks+=1
    return dict(p=p,projective_invertible_lines=len(invertible),shear_fibers=len(L),targets_with_full_nonzero_weights=checks)
def rk(p,A):
    piv={}
    for x in A:
        z=list(x)
        for i in range(len(z)):
            if not z[i]:continue
            if i in piv:z=[(u-z[i]*v)%p for u,v in zip(z,piv[i])]
            else:
                a=pow(z[i],-1,p);piv[i]=[a*u%p for u in z];break
    return len(piv)
def cent(p,n,xs):
    P=list(product(range(n),repeat=2))
    rows=[tuple(((i==r)*A.get((s,j),0)-A.get((i,r),0)*(j==s))%p for r,s in P) for A in xs for i,j in P]
    return n*n-rk(p,rows)
def audit_cent(p,n):
    X=cent(p,n,[E(0,i) for i in (1,2,3)])
    Y=cent(p,n,[E(0,0),E(0,1),E(1,0)])
    Z=cent(p,n,[add(E(0,0),E(1,1),p)])
    assert X==(n-1)*(n-3)+1
    assert Y==(n-2)**2+1
    assert Z==(n-2)**2+4
    return dict(p=p,n=n,common_image=X,rank_two_block=Y,single_rank_two=Z)
if __name__=='__main__':
    print(json.dumps(dict(trace_identity=[test_tensor(n,p) for n,p in ((3,5),(4,5),(3,7),(4,7))],
                          full_weight_fillers=[test_filler(p) for p in (5,7)],
                          centralizers=[audit_cent(5,n) for n in (4,6,8)]),indent=2))
