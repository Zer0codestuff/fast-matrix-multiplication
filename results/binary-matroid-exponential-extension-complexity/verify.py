#!/usr/bin/env python3
"""Exact physical verification over small fields, including positive genus."""
import itertools as it
import json
import random
from fractions import Fraction as Q

class Field:
    def __init__(self,h,poly):
        self.h=h; self.q=1<<h; self.poly=poly
        def mul(a,b):
            z=0
            while b:
                if b&1: z^=a
                b>>=1; a<<=1
                if a&self.q: a^=poly
            return z
        self.M=[[mul(a,b) for b in range(self.q)] for a in range(self.q)]
        self.inv=[0]+[self.M[a].index(1) for a in range(1,self.q)]
    def dot(self,a,b):
        z=0
        for x,y in zip(a,b): z^=self.M[x][y]
        return z
    def pow(self,a,k):
        z=1
        while k:
            if k&1: z=self.M[z][a]
            a=self.M[a][a]; k>>=1
        return z
    def lincomb(self,coeff,rows):
        return [self.dot(coeff,col) for col in zip(*rows)]
    def rank(self,cols):
        B={}
        for v in cols: self.insert(B,v)
        return len(B)
    def insert(self,B,v):
        v=list(v)
        for i in range(len(v)):
            x=v[i]
            if not x: continue
            if i in B:
                row=B[i]
                v=[a^self.M[x][b] for a,b in zip(v,row)]
            else:
                inv=self.inv[x]
                B[i]=[self.M[inv][a] for a in v]
                return True
        return False
    def extend(self,cols,n):
        B={}; basis=[]
        for v in it.chain(cols,([int(i==j) for i in range(n)] for j in range(n))):
            if self.insert(B,v): basis.append(list(v))
        assert len(basis)==n
        return basis
    def inverse_columns(self,cols):
        n=len(cols)
        A=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(zip(*cols))]
        for j in range(n):
            p=next(i for i in range(j,n) if A[i][j]); A[p],A[j]=A[j],A[p]
            A[j]=[self.M[self.inv[A[j][j]]][a] for a in A[j]]
            for i in range(n):
                if i==j: continue
                x=A[i][j]
                if x: A[i]=[a^self.M[x][b] for a,b in zip(A[i],A[j])]
        assert all(A[i][j]==int(i==j) for i in range(n) for j in range(n))
        return [r[n:] for r in A]
    def binary_cols(self,v):
        return [sum(self.M[1<<b][x]<<(self.h*i) for i,x in enumerate(v))
                for b in range(self.h)]

def br_insert(B,v):
    while v:
        j=v.bit_length()-1
        if j in B: v^=B[j]
        else: B[j]=v; return True
    return False

def brank(cols):
    B={}
    for v in cols: br_insert(B,v)
    return len(B)

def run_case(name,F,points,basis,a,b,c,g,exhaustive=False):
    m=len(points)
    C,D,W,Z,Z0,T=[basis(t) for t in (a,b,a+b,c,c-1,c+b)]
    d=len(D); k=a-2*g+1
    assert a>=2*g-1 and b>=2*g-1 and c>=2*g and c+b<m
    assert d==b-g+1 and k>=1
    assert all(F.rank(U)==len(U) for U in (C,D,W,Z,Z0,T))
    assert len(Z)==len(Z0)+1
    s=next(v for v in Z if F.rank(Z0+[v])==len(Z))
    sd=[[F.M[u][v] for u,v in zip(s,col)] for col in D]
    assert F.rank(W+sd)==len(W)+d
    allbases=F.extend(W+sd,m)
    H=F.inverse_columns(allbases)[len(W):len(W)+d]
    for w in W: assert all(F.dot(row,w)==0 for row in H)
    for j,w in enumerate(sd): assert [F.dot(row,w) for row in H]==[int(i==j) for i in range(d)]
    mul_controls=0
    for u,v in it.product(C,D):
        z=[F.M[x][y] for x,y in zip(u,v)]
        assert F.rank(W+[z])==len(W)
        assert not any(F.dot(row,z) for row in H)
        mul_controls+=1
    # Actual quotient by the independent bank (D_j,0), using the top basis D plus standards.
    Qinv=F.inverse_columns(F.extend(D,m))[d:]
    assert all(not any(F.dot(r,w) for r in Qinv) for w in D)
    top=[[r[i] for r in Qinv] for i in range(m)]
    hc=[list(x) for x in zip(*H)]
    ground={(i,u):top[i]+[F.M[u][v] for v in hc[i]]
            for i in range(m) for u in range(F.q)}
    bg={idx:F.binary_cols(v) for idx,v in ground.items()}
    fbank=[v+[0]*d for v in D]
    bf=[u for v in fbank for u in F.binary_cols(v)]
    assert brank(bf)==F.h*d
    assert brank([z for bank in bg.values() for z in bank])==F.h*m
    # Uniform projections, all small subsets in the two smallest cases, and deterministic samples otherwise.
    rng=random.Random(317+m+F.h)
    subsets=[]
    for t in range(1,k+1):
        if m<=16:
            subsets.extend(it.combinations(range(m),t))
        else:
            subsets.extend(tuple(sorted(rng.sample(range(m),t))) for _ in range(26))
    for J in subsets:
        assert F.rank([[v[i] for i in J] for v in C])==len(J)
    # Test literal physical center/basis ranks, both before and after quotient.
    if exhaustive:
        coeff=list(it.product(range(F.q),repeat=len(C)))
    else:
        coeff=[tuple([0]*len(C))]
        coeff += [tuple(int(i==j) for i in range(len(C))) for j in range(len(C))]
        coeff += [tuple(rng.randrange(F.q) for _ in C) for _ in range(24)]
    X=[F.lincomb(t,C) for t in coeff]
    Y=[[a^b for a,b in zip(x,s)] for x in X]
    rank_controls=0; extensions=0
    for isshift,bank in enumerate((X,Y)):
        for i,z in enumerate(bank):
            raw=[[int(v==j) for v in range(m)]+[F.M[z[j]][v] for v in hc[j]] for j in range(m)]
            assert F.rank(raw+fbank)==m+isshift*d
            assert F.rank([ground[j,u] for j,u in enumerate(z)])==m-d+isshift*d
            bc=[v for j,u in enumerate(z) for v in bg[j,u]]
            assert brank(bc)==F.h*(m-d+isshift*d)
            if i<8:
                assert brank([w for v in raw for w in F.binary_cols(v)]+bf)==F.h*(m+isshift*d)
            rank_controls+=1
            if not isshift and i<8:
                B={}; selected=[]
                for j,u in enumerate(z):
                    for l,v in enumerate(bg[j,u]):
                        if br_insert(B,v): selected.append((j,u,l))
                assert len(B)==F.h*(m-d)
                for (j,u),vs in bg.items():
                    if len(B)==F.h*m: break
                    for l,v in enumerate(vs):
                        if br_insert(B,v): selected.append((j,u,l))
                assert len(B)==F.h*m
                assert sum(z[j]==u for j,u,l in selected)==F.h*(m-d)
                extensions+=1
    # Verify actual labelled intersection and every claimed normalized objective identity.
    alpha=1+Q(d,2*(m-d)); beta=Q(3,2); Tcost=4*m
    margins=(1-alpha*(1-Q(d,m)),Q(d,m)/beta,(Q(d,m)-(beta-1)/Tcost)/beta)
    assert all(0<eta<=1 for eta in margins)
    noise=[]
    for eta in margins:
        p=eta/(2*F.h)
        assert 1-(1-p)**F.h<=eta/2
        noise.append(str(1-(1-p)**F.h-eta))
    slacks=[]; controls=0
    pairs=it.product(X,Y) if exhaustive else it.product(X[:16],Y[:16])
    for x,y in pairs:
        sx={(i,u,l) for i,u in enumerate(x) for l in range(F.h)}
        sy={(i,u,l) for i,u in enumerate(y) for l in range(F.h)}
        intersection=len(sx&sy); dist=sum(u!=v for u,v in zip(x,y))
        r=F.h*(m-d); size=F.h*m; outside=len(sy-sx)
        assert intersection==F.h*(m-dist) and outside==F.h*dist
        assert r-intersection==F.h*(dist-d)>=0
        assert Q(alpha*r-intersection,size)==Q(dist,m)-margins[0]
        assert Q(outside-Q(F.h*d,beta),size)==Q(dist,m)-margins[1]
        assert Q(size+Tcost*outside-Q(size+Tcost*F.h*d,beta),Tcost*size)==Q(dist,m)-margins[2]
        slacks.append(r-intersection); controls+=1
    exact_uniform=0
    if exhaustive:
        from collections import Counter
        for J in subsets:
            for bank in (X,Y):
                counts=Counter(tuple(v[i] for i in J) for v in bank)
                assert len(counts)==F.q**len(J)
                assert len(set(counts.values()))==1
                exact_uniform+=1
    return dict(name=name,field=F.q,genus=g,m=m,a=a,b=b,c=c,d=d,k=k,
        binary_ground=F.h*m*F.q,physical_binary_rank=F.h*m,
        products=mul_controls,uniform_projection_ranks=len(subsets),
        literal_uniform_distributions=exact_uniform,actual_selected_ranks=rank_controls,
        actual_greedy_extensions=extensions,all_objective_slack_cells=controls,
        min_slack=min(slacks),max_slack=max(slacks),noise_values=noise)

def rs(h,poly,a,b,c):
    F=Field(h,poly); points=list(range(F.q))
    return run_case("RS",F,points,lambda t:[[F.pow(x,i) for x in points] for i in range(t+1)],
                    a,b,c,0,exhaustive=h==2)

def herm(h,poly,r,a,b,c,exhaustive):
    F=Field(h,poly)
    points=[(x,y) for x in range(F.q) for y in range(F.q)
            if F.pow(y,r)^y==F.pow(x,r+1)]
    assert len(points)==r**3
    def basis(t):
        # Hermitian curve y^r+y=x^(r+1), one-point pole orders r,r+1;
        # monomials x^i y^j with j<r and distinct allowed pole orders.
        mon=[(i,j) for i in range(t//r+1) for j in range(r) if r*i+(r+1)*j<=t]
        assert len({r*i+(r+1)*j for i,j in mon})==len(mon)
        return [[F.M[F.pow(x,i)][F.pow(y,j)] for x,y in points] for i,j in mon]
    return run_case("Hermitian",F,points,basis,a,b,c,r*(r-1)//2,exhaustive)

out=[rs(2,0b111,0,1,2),rs(3,0b1011,2,2,5),
     rs(4,0b10011,3,5,9),herm(2,0b111,2,3,1,5,True),
     herm(4,0b10011,4,16,20,37,False)]
print(json.dumps({"cases":out,"status":"PASS","scope":"literal finite-field and binary matrices, positive genus, actual selected bases, all objective identities"},sort_keys=True,indent=2))
