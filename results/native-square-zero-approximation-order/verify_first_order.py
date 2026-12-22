from fractions import Fraction as Q
import json

class Field:
    def __init__(self,p): self.p=p
    def add(self,a,b): return (a+b)%self.p if self.p else a+b
    def mul(self,a,b): return (a*b)%self.p if self.p else a*b
    def neg(self,a): return (-a)%self.p if self.p else -a
    def inv(self,a): return pow(a,-1,self.p) if self.p else Q(1,a)
    def sum(self,L):
        z=sum(L)
        return z%self.p if self.p else z

def rk(F,A):
    A=[list(a) for a in A]
    h=0
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(h,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[h]=A[h],A[i]
        d=F.inv(A[h][j])
        A[h]=[F.mul(d,x) for x in A[h]]
        for k in range(h+1,len(A)):
            d=F.neg(A[k][j])
            A[k]=[F.add(a,F.mul(d,b)) for a,b in zip(A[k],A[h])]
        h+=1
    return h

def inv(F,A):
    n=len(A)
    A=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        i=next(i for i in range(j,n) if A[i][j])
        A[i],A[j]=A[j],A[i]
        d=F.inv(A[j][j])
        A[j]=[F.mul(d,x) for x in A[j]]
        for k in range(n):
            if k!=j:
                d=F.neg(A[k][j])
                A[k]=[F.add(a,F.mul(d,b)) for a,b in zip(A[k],A[j])]
    return [row[n:] for row in A]

def check(F,a,b,n,Ru,Rv,order,X,G,H,Y):
    # For padded order-two fixtures X,G,H,Y already have appropriate t-grades.
    # Per-index row vectors are sparse (order, scalar).
    def bank(s,side):
        if order==1:
            return [(1,X[i][s]) for i in range(a)]+[(0,G[i][s]) for i in range(b)] if side==0 else [(0,H[s][i]) for i in range(a)]+[(1,Y[s][i]) for i in range(b)]
        if side==0:
            return [(2-X[i][s][0],X[i][s][1]) for i in range(a)]+[(G[i][s][0],G[i][s][1]) for i in range(b)]
        return [(H[s][i][0],H[s][i][1]) for i in range(a)]+[(2-Y[s][i][0],Y[s][i][1]) for i in range(b)]
    c=0
    for l in range(n):
        for i in range(n):
            for j in range(n):
                vals=[0]*(order+1)
                for s in range(n):
                    if l and s!=l-1: continue
                    d=0 if l==0 else order
                    b0,b1=bank(s,0)[i],bank(s,1)[j]
                    dd=d+b0[0]+b1[0]
                    if dd<=order:
                        vals[dd]=F.add(vals[dd],F.mul(b0[1],b1[1]))
                target=0
                if l==0:
                    target=int(i==j)
                elif i>=a and j<a:
                    target=F.mul(Ru[l-1][i-a],Rv[l-1][j])
                assert vals==[0]*order+[target]
                c+=order+1
    return c

def unpadded(p,a,b):
    # A+ B- 1 rank-one edges of some bipartite trees cannot
    # form a circuit; fixtures use polynomial coefficient spans instead.
    # Hankel rank-one points on a rational normal curve are enough
    # whenever n slopes exist. Binary fixture uses hand-picked circuits.
    F=Field(p)
    n=a+b
    if p==2 and a*b>1 and min(a,b)>1:
        assert (a,b)==(2,2)
        Ru=[[1,0],[1,1],[0,1],[1,1]]
        # Four zero-sum factors (rank 3) in a 2-by-2 space.
        Rv=[[1,0],[0,1],[1,0],[1,1]]
    elif min(a,b)==1:
        vectors=[[int(i==j) for i in range(n-1)] for j in range(n-1)]+[[F.neg(1)]*(n-1)]
        Ru=[[1]]*n if a!=1 else vectors
        Rv=[[1]]*n if b!=1 else vectors
    else:
        points=list(range(n))
        ww=[F.inv(F.mul(1, __import__("functools").reduce(F.mul,[F.add(x,F.neg(y)) for y in points if x!=y],1))) for x in points]
        Ru=[[F.mul(w, pow(x,i,p) if p else x**i) for i in range(b)] for x,w in zip(points,ww)]
        Rv=[[pow(x,i,p) if p else x**i for i in range(a)] for x in points]
    G=[list(row) for row in zip(*Ru)]
    H=Rv
    flat=[[F.mul(u,v) for u in us for v in vs] for us,vs in zip(Ru,Rv)]
    assert rk(F,flat)==n-1 and all(F.sum(row)==0 for row in zip(*flat))
    X=[]
    for i in range(n):
        s=[int(i==j) for j in range(n)]
        if rk(F,G+X+[s])>len(G)+len(X): X.append(s)
        if len(X)==a: break
    D=inv(F, X+G)
    assert D and all(len(r)==n for r in D)
    # Normalize the upper block so the first a inverse columns equal H.
    T=[[F.sum(F.mul(X[i][k],H[k][j]) for k in range(n)) for j in range(a)] for i in range(a)]
    Ti=inv(F,T)
    X=[[F.sum(F.mul(Ti[i][k],X[k][j]) for k in range(a)) for j in range(n)] for i in range(a)]
    D=inv(F,X+G)
    assert [r[:a] for r in D]==H
    C=check(F,a,b,n,Ru,Rv,1,X,G,H,[r[a:] for r in D])
    return {"field_characteristic":p,"a":a,"b":b,"order":1,"positions":C}

def padded(p):
    F=Field(p)
    # E11,E12,E21,E22,-J padded into a=3,b=2,n=5.
    r0u=[[1,0],[1,0],[0,1],[0,1],[F.neg(1),F.neg(1)]]
    r0v=[[1,0],[0,1],[1,0],[0,1],[1,1]]
    flat=[[F.mul(u,v) for u in us for v in vs] for us,vs in zip(r0u,r0v)]
    assert rk(F,flat)==4 and all(F.sum(row)==0 for row in zip(*flat))
    G=[list(row) for row in zip(*r0u)]
    # Complete the active columns by one independent vector in ker G.
    H=[list(r) for r in r0v]
    from itertools import product
    alphabet=range(p) if p else range(2)
    for h in product(alphabet,repeat=5):
        if all(F.sum(F.mul(x,y) for x,y in zip(row,h))==0 for row in G):
            if rk(F,[list(z) for z in zip(*H)]+[list(h)])==3:
                H=[r+[x] for r,x in zip(H,h)]
                break
    assert len(H[0])==3
    X=[]
    for i in range(5):
        s=[int(i==j) for j in range(5)]
        if rk(F,G+X+[s])>len(G)+len(X): X.append(s)
        if len(X)==3: break
    T=[[F.sum(F.mul(X[i][k],H[k][j]) for k in range(5)) for j in range(3)] for i in range(3)]
    Ti=inv(F,T)
    X=[[F.sum(F.mul(Ti[i][k],X[k][j]) for k in range(3)) for j in range(5)] for i in range(3)]
    D=inv(F,X+G)
    assert [r[:3] for r in D]==H
    for i in range(3):
        X[i]=[(int(i==2),x) for x in X[i]]
    H=[[(int(i==2),x) for i,x in enumerate(r)] for r in H]
    G=[[(0,x) for x in row] for row in G]
    Y=[[(0,x) for x in row[3:]] for row in D]
    C=check(F,3,2,5,[r+[0] for r in r0u], [r+[0] for r in r0v],2,X,G,H,Y)
    return {"field_characteristic":p,"a":3,"b":2,"order":2,"positions":C}

U=[unpadded(p,a,b) for p in (0,2,3,5,7) for a,b in [(1,2),(2,1),(1,4),(2,2),(2,3),(3,3)] if min(a,b)==1 or (p==2 and (a,b)==(2,2)) or p==0 or p>=a+b]
B=[padded(p) for p in (0,2,3,5,7)]
print(json.dumps({"unpadded":U,"padded":B,"ordered_coefficients":sum(x["positions"] for x in U+B)},indent=2,sort_keys=True))
