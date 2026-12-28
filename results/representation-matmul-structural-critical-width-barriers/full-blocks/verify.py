from itertools import product
from random import Random
import json
rng=Random(882741)
counts={}
def bump(k,n=1): counts[k]=counts.get(k,0)+n
def mm(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]
def rank(A,p):
    A=[list(map(lambda x:x%p,r)) for r in A]
    h=0
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(h,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[h]=A[h],A[i]
        q=pow(A[h][j],-1,p)
        A[h]=[(x*q)%p for x in A[h]]
        for k in range(h+1,len(A)):
            q=A[k][j]
            if q:A[k]=[(x-q*y)%p for x,y in zip(A[k],A[h])]
        h+=1
        if h==len(A):break
    return h
def add(A,B,p):return [[(x+y)%p for x,y in zip(r,s)] for r,s in zip(A,B)]
def mat(d,p):return [[rng.randrange(p) for _ in range(d)] for _ in range(d)]
def zero(d):return [[0]*d for _ in range(d)]
def E(d,i,j):
    A=zero(d);A[i][j]=1;return A
def reshuffle(a,b,c,U,W,X,L,p,check=True):
    d=len(U[0][0]); inds=list(product(range(a),range(c),range(b)))
    H=[]; left=[]; right=[]
    for i,k,j in inds:
        H.append([])
        for h,l,jj in inds:
            M=mm(U[i*b+j],mm(W[jj],X[k],p),p)
            H[-1].append(sum(M[s][t]*L[h*c+l][s][t] for s,t in product(range(d),repeat=2))%p)
        if check:
            left.append([U[i*b+j][u][s]*X[k][t][v]%p for u,v,s,t in product(range(d),repeat=4)])
            right.append([W[j][s][t]*L[i*c+k][u][v]%p for u,v,s,t in product(range(d),repeat=4)])
    Hrank=rank(H,p); cap=min(b*d*d,c*d*d,d**4)
    assert Hrank<=cap
    assert Hrank<=b*rank([[z for row in M for z in row] for M in L],p)
    assert Hrank<=c*rank([[z for row in M for z in row] for M in U],p)
    if check:assert H==mm(left,list(map(list,zip(*right))),p)
    bump('block_cases');bump('coefficient_cells',len(inds)**2)
    if Hrank==cap:bump('sharp_block_caps')
    return H,cap
def identity(n):return [[int(i==j) for j in range(n)] for i in range(n)]
for p in (2,3,5,101):
    for a,b,c in [(1,2,3),(2,2,2),(2,3,3),(3,3,2),(3,4,3),(2,7,5),(2,5,7)]:
        H=zero(a*b*c);cap=0
        for d in (1,2,3):
            for _ in range(3):
                U=[mat(d,p) for j in range(a*b)]
                W=[mat(d,p) for j in range(b)]
                X=[mat(d,p) for j in range(c)]
                L=[mat(d,p) for j in range(a*c)]
                h,q=reshuffle(a,b,c,U,W,X,L,p)
                H=add(H,h,p);cap+=q
                assert rank(H,p)<=cap
                bump('sum_guards')
    # scalar slots give the literal target for arbitrary rectangles
    for a,b,c in product(range(1,4),repeat=3):
        H=zero(a*b*c)
        for i,j,k in product(range(a),range(b),range(c)):
            U=[[[int((u,v)==(i,j))]] for u,v in product(range(a),range(b))]
            W=[[[int(u==j)]] for u in range(b)]
            X=[[[int(v==k)]] for v in range(c)]
            L=[[[int((u,v)==(i,k))]] for u,v in product(range(a),range(c))]
            T,q=reshuffle(a,b,c,U,W,X,L,p)
            assert q==1
            H=add(H,T,p)
        assert H==identity(a*b*c)
        bump('scalar_exact_targets')
    # square-block coordinate tiling, true factorized W_j X_k = E_jk
    for d in (2,3):
        a,b,c=(2*d,2*d,2*d) if d==2 else (2*d,d,d)
        H=zero(a*b*c)
        for ii,jj,kk in product(range(a//d),range(b//d),range(c//d)):
            U=[E(d,i%d,j%d) if (i//d,j//d)==(ii,jj) else zero(d) for i,j in product(range(a),range(b))]
            W=[E(d,j%d,0) if j//d==jj else zero(d) for j in range(b)]
            X=[E(d,0,k%d) if k//d==kk else zero(d) for k in range(c)]
            L=[E(d,i%d,k%d) if (i//d,k//d)==(ii,kk) else zero(d) for i,k in product(range(a),range(c))]
            T,q=reshuffle(a,b,c,U,W,X,L,p,False)
            H=add(H,T,p)
        assert H==identity(a*b*c)
        bump('square_block_exact_targets')
# Cyclic group realization with distinct mixed radix levels and literal character powers.
# C_g for g=abc, using labels i, a*j, a*b*k. A exponent i-a*j; B exponent a*j-a*b*k.
# Off-inner contribution can collide with output if i=i', k=k' and j=j' modulo g only.
for p in (97,193,241):
    for a,b,c in [(2,2,2),(2,3,2),(2,2,3),(3,2,2),(2,3,4)]:
        g=a*b*c
        if (p-1)%g:continue
        w=next(w for w in range(2,p) if pow(w,g,p)==1 and len({pow(w,z,p) for z in range(g)})==g)
        H=zero(a*b*c)
        for r in range(g):
            U=[[[pow(w,(r*(i-a*j))%g,p)]] for i,j in product(range(a),range(b))]
            W=[[[pow(w,(r*a*j)%g,p)]] for j in range(b)]
            X=[[[pow(w,(-r*a*b*k)%g,p)]] for k in range(c)]
            L=[[[pow(g,-1,p)*pow(w,(-r*(i-a*b*k))%g,p)%p]] for i,k in product(range(a),range(c))]
            T,q=reshuffle(a,b,c,U,W,X,L,p)
            H=add(H,T,p)
        assert H==identity(g)
        bump('cyclic_exact_character_targets')
# Check parameterized polynomials and rank closure at parameter 0 with literal coefficients.
for p in (2,3,5,101):
    for a,b,c,d in [(2,3,3,2),(2,4,3,3),(3,3,2,2)]:
        U=[mat(d,p) for _ in range(a*b)]
        W=[mat(d,p) for _ in range(b)]
        X=[mat(d,p) for _ in range(c)]
        L=[mat(d,p) for _ in range(a*c)]
        U1=[mat(d,p) for _ in U]
        T0,_=reshuffle(a,b,c,U,W,X,L,p)
        T1,_=reshuffle(a,b,c,U1,W,X,L,p)
        for x in range(min(p,5)):
            Us=[add(M,[[x*z%p for z in r] for r in N],p) for M,N in zip(U,U1)]
            H,q=reshuffle(a,b,c,Us,W,X,L,p)
            assert H==add(T0,[[x*z%p for z in r] for r in T1],p)
            bump('parameter_coefficient_guards')
# For alpha=h/4, take eighth powers of min(d^2,d^4/s) <= d^(2+alpha)/s^(alpha/2).
for s,d,h in product(range(1,65),range(1,33),range(9)):
    lhs=min(s*d*d,d**4)
    assert lhs**8 * s**h <= d**(16+2*h)*s**8
    bump('exact_degree_moment_guards')
# Box lower V k^-7/8 is at least V K^-7/8 as k<=K.
for a,b,c in product(range(1,12),repeat=3):
    k=min(a,b,c)
    for K in (b,b+1,2*b,4*b):
        assert k<=K and K**7>=k**7
        bump('panel_cover_guards')
print(json.dumps(counts,sort_keys=True,indent=2))
