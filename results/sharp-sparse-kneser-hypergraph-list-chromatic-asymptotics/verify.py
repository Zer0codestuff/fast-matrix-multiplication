from itertools import combinations, product
from math import comb
from collections import Counter
import json

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def hypergraph(n,k,r):
    V=tuple(map(frozenset,combinations(range(n),k)))
    E=tuple(frozenset(I) for I in combinations(range(len(V)),r)
            if len(frozenset().union(*(V[i] for i in I)))==r*k)
    return V,E

def maximal_families(V,E):
    U=frozenset(range(len(V)))
    for size in range(len(V)+1):
        for I in combinations(U,size):
            I=frozenset(I)
            if any(e<=I for e in E):
                continue
            if all(any(e<=I|{v} for e in E) for v in U-I):
                yield I

def family_controls():
    out=[]
    for n,k,r in ((3,1,3),(4,1,4),(4,2,2),(5,2,2),(6,2,2),(6,2,3)):
        V,E=hypergraph(n,k,r)
        MF=tuple(maximal_families(V,E))
        assert len(MF)<=(C(n,(r-1)*k)+1)**C(r*k,k)
        witnesses=0
        pairs=0
        maxcert=0
        for F in MF:
            assert len(F)*(n//k)<=(r-1)*len(V)
            U=sorted({tuple(sorted(frozenset().union(*(V[i] for i in I))))
                      for I in combinations(sorted(F),r-1)
                      if len(frozenset().union(*(V[i] for i in I)))==(r-1)*k})
            U=list(map(frozenset,U))
            def fam(LL):
                return frozenset(i for i,A in enumerate(V) if all(A&X for X in LL))
            assert fam(U)==F
            pos=0
            while pos<len(U):
                W=U[:pos]+U[pos+1:]
                if fam(W)==F:
                    U=W
                else:
                    pos+=1
            assert fam(U)==F
            assert len(U)<=C(r*k,k)
            maxcert=max(maxcert,len(U))
            WW=[]
            for i,X in enumerate(U):
                bigger=fam(U[:i]+U[i+1:])-F
                assert bigger
                A=V[min(bigger)]
                assert not A&X
                assert all(A&Y for j,Y in enumerate(U) if i!=j)
                WW.append(A)
                witnesses+=1
            for i,j in combinations(range(len(U)),2):
                assert U[i]&WW[j] and U[j]&WW[i]
                assert all(a!=b for a in U[i]&WW[j] for b in U[j]&WW[i])
                pairs+=1
        out.append(dict(n=n,k=k,r=r,vertices=len(V),edges=len(E),maximal_families=len(MF),
                        max_certificate=maxcert,witnesses=witnesses,cross_pairs=pairs))
    return out

def binomial_controls():
    diff=convex=prod=J=0
    for u in range(1,51):
        for l in range(1,u+1):
            A=[C(u-j,l) for j in range(u+1)]
            for j in range(u):
                assert A[j]-A[j+1]==C(u-j-1,l-1)
                diff+=1
            for j in range(u-1):
                assert A[j]-A[j+1]>=A[j+1]-A[j+2]>=0
                convex+=1
            b=u-l+1
            for d in range(b+1):
                assert A[d]*b**l>=A[0]*(b-d)**l
                prod+=1
    for u in range(1,9):
        for l in range(1,u+1):
            A=[C(u-j,l) for j in range(u+1)]
            for m in range(1,5):
                for v in product(range(u+1),repeat=m):
                    assert sum(A[j] for j in v)>=m*A[(sum(v)+m-1)//m]
                    J+=1
    return dict(pascal=diff,convexity=convex,product_lower=prod,jensen=J)

def list_controls():
    out=[]
    for n,k,r,u,l in ((4,2,2,3,2),(3,1,3,3,2),(4,1,4,3,2),(5,2,2,2,1)):
        V,E=hypergraph(n,k,r)
        MF=tuple(maximal_families(V,E))
        # Membership-pattern tuples, one fixed maximal family per ordinary color.
        masks=tuple(tuple(frozenset(j for j,F in enumerate(fs) if i in F)
                          for i in range(len(V)))
                    for fs in product(MF,repeat=u))
        assignments=positive=0
        possible=tuple(map(frozenset,combinations(range(u),l)))
        for L in product(possible,repeat=len(V)):
            literal=any(all(len({c[i] for i in e})>1 for e in E)
                        for c in product(*(sorted(a) for a in L)))
            hit=any(all(a&b for a,b in zip(L,M)) for M in masks)
            assert literal==hit
            assignments+=1
            positive+=int(literal)
        out.append(dict(n=n,k=k,r=r,u=u,l=l,assignments=assignments,proper=positive,
                        tuples=len(masks)))
    return out

def centers_controls():
    out=[]
    for n in range(2,9):
        for k in range(1,n//2+1):
            for r in range(2,min(4,n//k)+1):
                V,E=hypergraph(n,k,r)
                s=r-1
                hits=Counter()
                num=0
                for X in product(range(n),repeat=s):
                    A=frozenset(i for i,W in enumerate(V) if W.intersection(X))
                    assert all(not e<=A for e in E)
                    hits.update(A)
                    num+=1
                assert num==n**s
                assert all(hits[i]==n**s-(n-k)**s for i in range(len(V)))
                # One reserve symbol plus n^s center tuples, independently per color.
                c=tuple(product(range(n),repeat=s))+(None,)
                sample=V[0]
                absent=Counter()
                for x,y in product(c,repeat=2):
                    if all(z is None or not sample.intersection(z) for z in (x,y)):
                        absent[int(x is None)+int(y is None)]+=1
                for j in range(3):
                    assert absent[j]==C(2,j)*((n-k)**s)**(2-j)
                out.append(dict(n=n,k=k,r=r,center_tuples=num,vertex_counts=len(V),
                                reserve_category_pairs=len(c)**2))
    return out

def finite_certificates():
    out=[]
    # Strict integer sufficient tests for (1) using log(M+1) < bit_length(M+1).
    for n,k,r,u,l in ((1000,10,2,5000,1000),(1000,10,3,2500,500),
                      (5000,8,5,5000,1000),(100,4,2,80,10),(120,5,3,100,10)):
        N=C(n,k)
        M=C(n,(r-1)*k)
        B=C(r*k,k)
        h=n//k
        d=((r-1)*u+h-1)//h
        lhs=N*C(u-d,l)
        rhs=u*B*(M+1).bit_length()*C(u,l)
        out.append(dict(n=n,k=k,r=r,u=u,l=l,d=d,positive_sufficient=int(lhs>rhs)))
    assert all(row['positive_sufficient'] for row in out[:3]),out
    return out

print(json.dumps(dict(maximal=family_controls(),binomial=binomial_controls(),
                      lists=list_controls(),centers=centers_controls(),
                      finite=finite_certificates()),indent=2,sort_keys=True))
