#!/usr/bin/env python3
"""Finite exact graph-polynomial controls; no coloring algorithm or benchmark."""
import itertools as it
import json
import math
from collections import Counter

counts=Counter()

def accum(D,k,c,p):
    z=(D.get(k,0)+c)%p
    if z:D[k]=z
    elif k in D:del D[k]

def plus(A,B,p,c=1):
    C=dict(A)
    for k,v in B.items():accum(C,k,c*v,p)
    return C

def times(A,c,p):
    return {k:z for k,v in A.items() if (z:=v*c%p)}

def inc(d,u,v,k=1):
    r=list(d);r[u]+=k;r[v]+=k;return tuple(r)

def mul(A,u,v,p):
    C={}
    for i,c in A.items():
        j=list(i);j[u]+=1;accum(C,tuple(j),c,p)
        j=list(i);j[v]+=1;accum(C,tuple(j),-c,p)
    return C

def omega(A,d,u,v,p):
    C={}
    for i,c in A.items():
        if i[u] and d[v]>i[v]:
            j=list(i);j[u]-=1
            accum(C,tuple(j),c*i[u]*(d[v]-i[v]),p)
        if i[v] and d[u]>i[u]:
            j=list(i);j[v]-=1
            accum(C,tuple(j),-c*i[v]*(d[u]-i[u]),p)
    return C

def T(A,d,u,v,p):
    return omega(mul(A,u,v,p),inc(d,u,v),u,v,p)

def inverse_coeff(a,b,p):
    q=[1]
    for j in range(min(a,b)+1):
        c=(j+1)*(a+b-j+2)%p
        assert c
        r=[0]*(len(q)+1)
        for i,v in enumerate(q):
            r[i]=(r[i]-c*v)%p;r[i+1]=(r[i+1]+v)%p
        q=r
    assert q[0]
    return tuple((-x*pow(q[0],-1,p))%p for x in q[1:])

def tinv(A,d,u,v,p):
    C={}
    for c in inverse_coeff(d[u],d[v],p):
        C=plus(C,A,p,c);A=T(A,d,u,v,p)
    return C

def w(d,i,p):
    return ((-1)**i)*pow(math.comb(d,i),-1,p)%p

def pair(A,B,d,p):
    s=0
    for i,c in A.items():
        j=tuple(a-b for a,b in zip(d,i))
        b=B.get(j,0)
        if b:
            r=math.prod(w(a,k,p) for a,k in zip(d,i))
            s=(s+c*b*r)%p
    return s

def shift(A,d,p,s):
    C={}
    for i,c in A.items():
        for j in it.product(*(range(k+1) for k in i)):
            t=c
            for k,l in zip(i,j):
                t=t*math.comb(k,l)*pow(s,k-l,p)%p
            accum(C,j,t,p)
    return C

def degree(G,n):
    d=[0]*n
    for u,v in G:d[u]+=1;d[v]+=1
    return tuple(d)

def polynomial(G,n,p):
    A={(0,)*n:1}
    for u,v in G:A=mul(A,u,v,p)
    return A

def gkey(G):
    return tuple(sorted(G))

def gmul(A,u,v,p):
    C={}
    for G,c in A.items():accum(C,gkey(G+((u,v),)),c,p)
    return C

def orient(edge,u):
    a,b=edge
    if a==u:return b,1
    if b==u:return a,-1
    return None

def gomega(A,u,v,p):
    C={}
    for G,c in A.items():
        for i,e in enumerate(G):
            oi=orient(e,u)
            if oi is None:continue
            for j,f in enumerate(G):
                oj=orient(f,v)
                if oj is None:continue
                if i==j:
                    assert e==(u,v)
                    accum(C,gkey(tuple(x for k,x in enumerate(G) if k!=i)),2*c,p)
                    continue
                a,s=oi;b,t=oj
                if a==b:continue
                if a>b:a,b=b,a;s=-s
                H=gkey(tuple(x for k,x in enumerate(G) if k!=i and k!=j)+((a,b),))
                accum(C,H,c*s*t,p)
    return C

def gt(A,u,v,p):
    return gomega(gmul(A,u,v,p),u,v,p)

def gtinv(A,d,u,v,p):
    C={}
    for c in inverse_coeff(d[u],d[v],p):
        C=plus(C,A,p,c);A=gt(A,u,v,p)
    return C

def gpoly(A,n,p):
    C={}
    for G,c in A.items():C=plus(C,polynomial(G,n,p),p,c)
    return C

def pinv_controls():
    for p in (3,5,7,11,13,17,19):
        for a in range(p-1):
            for b in range(p-1-a-1):
                d=(a,b)
                for i,j in it.product(range(a+1),range(b+1)):
                    A={(i,j):1}
                    # Actual inverse on every local basis element.
                    assert tinv(T(A,d,0,1,p),d,0,1,p)==A
                    counts["local_inverse_basis"]+=1
                    # Exact signed adjoint nonzero and zero coefficient cells.
                    M=mul(A,0,1,p)
                    for h,k in it.product(range(a+2),range(b+2)):
                        Z={(h,k):1}
                        left=pair(M,Z,(a+1,b+1),p)
                        right=pair(A,omega(Z,(a+1,b+1),0,1,p),d,p)
                        assert left*((a+1)*(b+1))%p==right
                        counts["adjoint_cells"]+=1
                for j in range(min(a,b)+1):
                    d0=(a-j,b-j)
                    for i,k in it.product(range(d0[0]+1),range(d0[1]+1)):
                        A={(i,k):1};F=A
                        for z in range(j):F=mul(F,0,1,p)
                        scalar=(j+1)*(a+b-j+2)
                        left=plus(T(F,d,0,1,p),times(F,scalar,p),p,-1)
                        right=omega(A,d0,0,1,p)
                        for z in range(j+1):right=mul(right,0,1,p)
                        assert left==right
                        counts["filtered_degree_cells"]+=1

def modular_controls():
    for p in (3,5,7,11,13,17,19,23,29,31):
        m=p-2
        e=polynomial(((0,1),)*m,2,p)
        assert pair(e,e,(m,m),p)==p-1
        assert shift(e,(m,m),p,1)==e
        counts["fixed_line"]+=2
        for i in range(m+1):
            assert w(m,i,p)==pow(i+1,-1,p)
            assert w(m,m-i,p)==-w(m,i,p)%p
            counts["prime_weights"]+=2
        for d in range(m+1):
            k=m-d
            for i,j in it.product(range(d+1),repeat=2):
                A={(i,j):1}
                for z in range(k):A=mul(A,0,1,p)
                r=sum(c*w(m,a,p) for (a,b),c in A.items() if a+b==m)%p
                expected=math.factorial(d)*math.factorial(k)*w(d,i,p)%p if i+j==d else 0
                assert r==expected
                counts["literal_vertical_contraction"]+=1
        for r in range(m):
            # Literal translates in the cyclic basis, orthogonality, and
            # diagonal constant-orbit test by actual sum of coefficients.
            row={}
            for s in range(p):
                A={}
                for i,j in it.product(range(r+2),range(m+1)):
                    c=math.comb(r+1,i)*math.comb(m,j)*pow(s,r+1-i+m-j,p)%p
                    if c:A[(i,j)]=c
                assert pair(A,e,(m,m),p)==0
                for j in range(m):
                    assert 0<=A.get((j,0),0)<p
                    accum(row,j,A.get((j,0),0),p)
                    counts["orbit_constant_cells"]+=1
                counts["orbit_orthogonal"]+=1
            assert row=={r:(-(r+1))%p}

def dual(G,n,p):
    A={():1};X={(0,)*n:1}
    F={(0,)*n:1};d=(0,)*n
    for u,v in G:
        # Physical graph-product derivative rule on arbitrary accumulated
        # product banks, not only the input graph.
        assert gpoly(gomega(A,u,v,p),n,p)==omega(gpoly(A,n,p),d,u,v,p)
        counts["graph_derivative_bank"]+=1
        c=(d[u]+1)*(d[v]+1)
        A=times(gmul(gtinv(A,d,u,v,p),u,v,p),c,p)
        X=times(mul(tinv(X,d,u,v,p),u,v,p),c,p)
        F=mul(F,u,v,p);d=inc(d,u,v)
        assert all(degree(R,n)==d for R in A)
        counts["actual_graph_products"]+=len(A)
        assert gpoly(A,n,p)==X
        assert pair(F,X,d,p)==1
        counts["literal_partial_adjoint"]+=1
    assert d==degree(G,n)
    for R,c in sorted(A.items()):
        B=polynomial(R,n,p)
        if pair(F,B,d,p):
            assert degree(R,n)==d
            return F,B,R,d
    raise AssertionError("no nonzero actual copy")

def sign(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

def clique_exp(m,blocks,n):
    for xs in it.product(*(it.permutations(range(m+1)) for _ in blocks)):
        A=[0]*n;s=1
        for block,x in zip(blocks,xs):
            for v,k in zip(block,x):A[v]=k
            s*=sign(x)
        yield tuple(A),s

def clique_sign(a,m,blocks):
    s=1
    for block in blocks:
        x=tuple(a[v] for v in block)
        if sorted(x)!=list(range(m+1)):return 0
        s*=sign(x)
    return s

def actual_central(F,B,d,p,blocks,copy):
    m=p-2;n=len(d);k=tuple(m-z for z in d)
    s=0;h=0;N=n*2;b=len(blocks)+len(copy)
    for A,sa in clique_exp(m,blocks,n):
        # A is exponent of Gamma on original positions, complementary to H.
        # Direct clique-factor projection uses the same assignment as H itself.
        C=tuple(m-i for i in A)
        sb=clique_sign(A,m,copy)
        if sb:
            h=(h+clique_sign(C,m,blocks)*sb*math.prod(w(m,i,p) for i in A))%p
            counts["literal_clique_pair_terms"]+=1
        for i,c in F.items():
            r=tuple(a-z for a,z in zip(A,i))
            if any(z<0 or z>kv for z,kv in zip(r,k)):continue
            v=math.prod(((-1)**(kv-z))*math.comb(kv,z) for z,kv in zip(r,k))%p
            for j,dj in B.items():
                target=tuple(b+kv-z for b,kv,z in zip(j,k,r))
                st=clique_sign(target,m,copy)
                if st:
                    s=(s+sa*st*c*dj*v)%p
                    counts["literal_central_coefficient_addends"]+=1
    # In h, the H exponent on original is A, on copy C=m-A.
    # Vandermonde signs are sign(m-exponent); above uses sign(C) and sign(A).
    assert h
    q=pair(F,B,d,p)*math.prod(math.factorial(z)*math.factorial(kv) for z,kv in zip(d,k))%p
    assert q
    W=math.prod(w(m,i,p) for i in range(m+1))%p
    predicted=pow(W,-b,p)*((-1)**(N//2))*q*h%p
    assert predicted and s==predicted,(p,d,blocks,copy,s,predicted,h,q)
    counts["actual_nonzero_central"]+=1
    return {"central":s,"clique_projection":h,"copy_projection":q}

def check_graphs():
    data=[]
    # Exhaustive small graph products and larger heterogeneous degree
    # sequences. Degrees and endpoints are explicitly checked.
    for p,n in ((3,2),(5,4),(7,4),(11,5)):
        possible=list(it.combinations(range(n),2))
        for mask in range(1<<len(possible)):
            G=tuple(e for j,e in enumerate(possible) if mask>>j&1)
            d=degree(G,n)
            if any(d[u]+d[v]>=p for u,v in G):continue
            F,B,R,d=dual(G,n,p)
            counts["literal_graphs"]+=1
            if n==p-1:
                b=(tuple(range(n)),)
                z=actual_central(F,B,d,p,b,b)
                data.append({"prime":p,"edges":G,"copy":R,"literal":z})
    cases=[
        (3,4,((0,2),(1,3)),((0,1),(2,3)),((0,3),(1,2))),
        (5,8,((0,1),(1,2),(2,3),(0,3)),((0,2,4,6),(1,3,5,7)),((0,1,6,7),(2,3,4,5))),
        (5,8,((0,2),(1,2),(3,4),(4,5),(5,6),(6,7)),((0,1,2,7),(3,4,5,6)),((0,3,4,5),(1,2,6,7))),
        (7,6,tuple(it.combinations(range(4),2)),(tuple(range(6)),),(tuple(range(6)),)),
        (7,6,tuple((i,j) for i in range(3) for j in range(3,6)),(tuple(range(6)),),(tuple(range(6)),)),
        (7,6,((0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,4),(2,5)),(tuple(range(6)),),(tuple(range(6)),)),
        (7,6,((0,1),(0,2),(0,3),(0,4),(0,5)),(tuple(range(6)),),(tuple(range(6)),))
    ]
    for p,n,G,b,c in cases:
        G=gkey(G);d=degree(G,n)
        assert all(d[u]+d[v]<p for u,v in G)
        F,B,R,d=dual(G,n,p)
        counts["literal_graphs"]+=1
        z=actual_central(F,B,d,p,b,c)
        data.append({"prime":p,"edges":G,"copy":R,"literal":z})
    return data

def main():
    pinv_controls();modular_controls();data=check_graphs()
    print(json.dumps({"counts":dict(sorted(counts.items())),"actual_nonzero_central_cases":data},sort_keys=True,indent=2))
if __name__=="__main__":main()
