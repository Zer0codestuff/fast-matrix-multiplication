#!/usr/bin/env python3
"""Replay the literal binary tag sums, private finite models and order-two tapes."""
from itertools import product
from collections import Counter
import json

c=Counter()
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def tr(a):
    return [list(z) for z in zip(*a)]
def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col))&1 for col in tr(b)] for row in a]
def tmp(A):
    A=[row[:] for row in A]
    E=eye(len(A)); p=[]
    for j in range(len(A[0])):
        i=len(p)
        k=next((k for k in range(i,len(A)) if A[k][j]),None)
        if k is None: continue
        A[i],A[k]=A[k],A[i]
        E[i],E[k]=E[k],E[i]
        for k in range(len(A)):
            if k!=i and A[k][j]:
                A[k]=[x^y for x,y in zip(A[k],A[i])]
                E[k]=[x^y for x,y in zip(E[k],E[i])]
        p.append(j)
        if len(p)==len(A): break
    return A,E,p
def kern(A):
    R,E,p=tmp(A); n=len(A[0])
    return [[1 if k==j else R[p.index(k)][j] if k in p else 0
             for k in range(n)] for j in range(n) if j not in p]
def ri(A):
    R,E,p=tmp(A)
    assert len(p)==len(A)
    return [E[p.index(j)] if j in p else [0]*len(A) for j in range(len(A[0]))]
def rk(A):
    return len(tmp(A)[2]) if A else 0
def outer(x,y):
    return [[a*b for b in y] for a in x]
def fl(A):
    return [z for r in A for z in r]
def zero(m,n):
    return [[0]*n for _ in range(m)]
def add(A,B):
    return [[x^y for x,y in zip(a,b)] for a,b in zip(A,B)]
def plus(A,B):
    return [x^y for x,y in zip(A,B)]
def polmul(x,y):
    r=0
    for j in range(3):
        if (x>>j)&1: r^=y<<j
    return r&7

# Test reduction using sparse polynomials in the entries of Z.
def clause_format(clauses):
    nv=1+max(abs(l) for clause in clauses for l in clause)
    tags=(nv+4*len(clauses),nv+4*len(clauses)+1)
    n=tags[-1]+1
    pairs=[(i,j) for i in range(n) for j in range(i,n)]
    def f(*terms):
        coeff=[0]*len(pairs)
        for i,j in terms: coeff[pairs.index(tuple(sorted((i,j))))]^=1
        return coeff
    rows=[f((j,j),(0,j)) for j in range(1,n)]
    for h,clause in enumerate(clauses):
        w=[nv+4*h+i for i in range(3)]
        y=nv+4*h+3
        for v,l in zip(w,clause):
            rows.append(f((0,v),(0,abs(l))))
        L=[[v]+([0] if l>0 else []) for v,l in zip(w,clause)]
        rows.append(f((0,y),*product(L[0],L[1])))
        rows.append(f(*[(y,v) for v in L[2]]))
    assert rk(rows+[f((0,0)),f((0,tags[0])),f((0,tags[1]))])==rk(rows)+3
    c["boolean_linear_quotient_checks"]+=1
    def check(v):
        z=[v[i]*v[j] for i,j in pairs]
        return not any(sum(x*y for x,y in zip(z,row))&1 for row in rows)
    checks=0
    for orig in product((0,1), repeat=nv-1):
        for ts in product((0,1),repeat=2):
            witness=[1]+list(orig)
            sat=True
            for clause in clauses:
                occ=[orig[abs(l)-1] for l in clause]
                un=[v^int(l>0) for v,l in zip(occ,clause)]
                witness.extend(occ+[un[0]*un[1]])
                sat &= not (un[0] and un[1] and un[2])
            witness.extend(ts)
            assert check(witness)==sat
            checks+=1
    c["literal_boolean_assignment_checks"]+=checks
for A in [[(1,1,1)],[(1,1,1),(-1,-1,-1)],[(1,-2,3),(-1,-2,-3),(1,-1,2)],[(1,2,1),(-2,-2,2)]]:
    clause_format(A)

def circuit_tape(d, x, ell):
    # Fixed primitive arrays from paired additive Latin squares, then dual rows
    # found by elimination over F2. Used only as small upper fixtures.
    a,b=d-2,d-1
    H=[]
    for k in [0,a,b]:
        M=zero(d,d)
        M[0][k]=M[k][0]=1
        M[k][k]=1
        H.append(M)
    K=[]
    for i in range(1,d):
        for j in range(i+1,d):
            M=zero(d,d); M[i][j]=M[j][i]=1
            K.append(M)
    for i in range(1,a):
        M=zero(d,d); M[0][i]=M[i][0]=M[i][i]=1
        K.append(M)
    D=zero(d,d); D[a][b]=D[b][a]=1
    j=K.index(D)
    K[0],K[j]=K[j],K[0]
    for Y in K[1:]: K[0]=add(K[0],Y)
    assert rk([fl(k) for k in K])==len(K)
    assert fl(D)==[sum(v)&1 for v in zip(*map(fl,K))]
    pairs=[(i,j,(i+j+k)%ell) for k in range(2) for i in range(ell) for j in range(ell)]
    N=len(pairs)
    Y=[[int(P[t]==i) for P in pairs] for t in range(3) for i in range(ell)]
    Y=[Y[i] for i in tmp(tr(Y))[2]]
    r=len(Y)
    Q=kern(Y)
    A=mm(Q,tr(Q))
    ix=tmp(tr(A))[2][:d]
    U=[Q[i] for i in ix]
    assert len(U)==d
    V=mm(tr(ri([A[i] for i in ix])),Q)
    assert mm(U,tr(V))==eye(d)
    assert not any(fl(mm(Y,tr(U)))+fl(mm(Y,tr(V)))+fl(mm(Y,tr(Y))))
    gs,bs=[],[]
    for i,M in enumerate(K):
        L=mm(M,U)
        for f in range(N):
            t=[Y[k][f] for k in range(r)]
            tail=[0]*(r*i)+t+[0]*(r*(len(K)-i-1))
            gs.append([z[f] for z in L]+tail)
            bs.append([z[f] for z in V]+tail)
    k=len(gs)
    for u,v in product((0,1),repeat=2):
        z=x+[u,v]+[0]*(r*len(K))
        gs.append(z[:]); bs.append(z[:])
    n=k+4
    old=[[i*j for i in g for j in b] for g,b in zip(gs,bs)]
    assert not any(sum(t)&1 for t in zip(*old))
    assert rk(old)==n-1
    a0=d+r*len(K); b0=a0
    desired=old[:k]
    for M in H:
        T=zero(b0,a0)
        for i in range(d): T[i][:d]=M[i]
        desired.append(fl(T))
    assert rk(desired)==n-1 and rk(desired+old)==n-1
    G=tr(gs); B=tr(bs)
    assert n>a0+b0
    extras=[]
    for v in kern(G):
        if rk(B+extras+[v])>a0+len(extras): extras.append(v)
    C=B+extras
    assert len(C)==n-b0 and rk(C)==n-b0
    X=tr(ri(C)); Y0=ri(G)
    Y=add(Y0,mm(mm(tr(C),X),Y0))
    assert not any(fl(mm(X,Y)))
    assert mm(G,Y)==eye(b0)
    W=[[v<<(2 if i<a0 else 1) for v in row] for i,row in enumerate(X)]+G
    Z=tr(B+[[v<<1 for v in row] for row in extras])
    Z=[z+[v<<2 for v in y] for z,y in zip(Z,Y)]
    for i,j in product(range(n),repeat=2):
        t=0
        for k0 in range(n): t^=polmul(W[i][k0],Z[k0][j])
        assert t==(4 if i==j else 0)
        c["literal_identity_coefficients"]+=3
    # Exact nil slices may be read in any basis of the first n−1 dyads.
    for slot,raw in enumerate(old[:-1]):
        for i,j in product(range(n),repeat=2):
            v=polmul(4,polmul(W[i][slot],Z[slot][j]))
            expected=raw[(i-(n-b0))*a0+j]<<2 if i>=n-b0 and j<a0 else 0
            assert v==expected
            c["literal_nil_tensor_coefficients"]+=3
    c["normalized_tag_quotient_coordinates"]+=12
    
circuit_tape(3,[1],3)
circuit_tape(4,[1,0],3)
circuit_tape(4,[1,1],3)
print(json.dumps(dict(c),sort_keys=True,indent=2))
