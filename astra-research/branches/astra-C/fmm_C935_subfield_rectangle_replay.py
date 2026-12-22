#!/usr/bin/env python3
from itertools import product
from random import Random

def field(p, f):
    m=len(f); q=p**m
    def coeff(i): return [(i//p**j)%p for j in range(m)]
    def val(c): return sum((x%p)*p**j for j,x in enumerate(c))
    C=list(map(coeff,range(q)))
    def add(a,b): return val([x+y for x,y in zip(C[a],C[b])])
    def neg(a): return val([-x for x in C[a]])
    def mul(a,b):
        g=[0]*(2*m-1)
        for i,j in product(range(m),repeat=2): g[i+j]+=C[a][i]*C[b][j]
        for j in range(2*m-2,m-1,-1):
            t=g[j]%p
            for i in range(m): g[j-m+i]-=t*f[i]
        return val(g[:m])
    def power(a,e):
        r=1
        for _ in range(e):r=mul(r,a)
        return r
    assert all(any(mul(a,b)==1 for b in range(1,q)) for a in range(1,q))
    return q,add,neg,mul,power

def m_add(a,b):return tuple(x+y for x,y in zip(a,b))
def m_mul(a,b):
    v,w,x,y=a
    z,s,t,u=b
    return (v*z+w*t,v*s+w*u,x*z+y*t,x*s+y*u)

def fixture(p,f,s):
    q,add,neg,mul,power=field(p,f)
    L=[i for i in range(q) if power(i,s)==i]
    assert len(L)==s and all(add(a,b) in L and mul(a,b) in L for a,b in product(L,repeat=2))
    rep=[]
    remaining=set(range(q))
    while remaining:
        a=min(remaining);rep.append(a)
        remaining.difference_update(add(a,l) for l in L)
    assert len(rep)==q//s
    def isedge(A,B):return B[1]==add(A[1],mul(A[0],B[0]))
    coords=list(product(range(q),repeat=2))
    direct={(A,B) for A in coords for B in coords if isedge(A,B)}
    rng=Random(937+p+s+q)
    def sample():return tuple(rng.randrange(-3,4) for _ in range(4))
    Adata={a:[sample() for _ in range(s*s)] for a in coords}
    Bdata={a:[sample() for _ in range(s*s)] for a in coords}
    def dot(u,v,reverse=False):
        r=(0,0,0,0)
        for a,b in zip(u,v):r=m_add(r,m_mul(b,a) if reverse else m_mul(a,b))
        return r
    seen={}; cells=0
    for a0,x0,zz in product(rep,repeat=3):
        rows=[((add(a0,t), add(add(zz,b),neg(mul(x0,t)))),t,b) for t,b in product(L,repeat=2)]
        cols=[((add(x0,z), add(add(add(zz,y),mul(a0,x0)),mul(a0,z))),z,y) for z,y in product(L,repeat=2)]
        assert len({A for A,_,_ in rows})==len({B for B,_,_ in cols})==s*s
        local=0
        for (A,t,b),(B,z,y) in product(rows,cols):
            cells+=1
            g=y==add(b,mul(t,z))
            assert g==isedge(A,B)
            if not g:continue
            local+=1
            assert (A,B) not in seen
            seen[A,B]=dot(Adata[A],Bdata[B])
        assert local==s**3
    assert set(seen)==direct and len(direct)==q**3 and cells==(q//s)**3*s**4
    reverse=0
    for A,B in direct:
        assert seen[A,B]==dot(Adata[A],Bdata[B])
        reverse+=seen[A,B]!=dot(Adata[A],Bdata[B],True)
    assert reverse>0
    print(f"Q={q} s={s} subfield={L} blocks={(q//s)**3} dense cells={cells} exact ordered outputs={len(seen)} reversed wrong={reverse}")

if __name__=="__main__":
    for p,f,s in [(2,[1,1],2),(2,[1,1,0],2),(3,[1,0],3),(2,[1,1,0,0],4)]:
        fixture(p,f,s)
    print("ALL PASS")

