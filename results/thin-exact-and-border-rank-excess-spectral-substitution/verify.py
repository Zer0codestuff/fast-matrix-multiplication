#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import json, random

def inv(M,p):
    n=len(M)
    if n==0: return []
    A=[[x%p for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(M)]
    for j in range(n):
        k=next((k for k in range(j,n) if A[k][j]),None)
        if k is None: return None
        A[j],A[k]=A[k],A[j]
        v=pow(A[j][j],-1,p)
        A[j]=[(v*x)%p for x in A[j]]
        for k in range(n):
            if k!=j:
                v=A[k][j]
                A[k]=[(x-v*y)%p for x,y in zip(A[k],A[j])]
    return [row[n:] for row in A]

def rank(M,p):
    A=[[(x%p) for x in row] for row in M]
    if not A: return 0
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[k]=A[k],A[i]
        v=pow(A[k][j],-1,p)
        A[k]=[(v*x)%p for x in A[k]]
        for i in range(k+1,len(A)):
            v=A[i][j]
            A[i]=[(x-v*y)%p for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A): break
    return k

def matmul(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]

def transpose(A): return list(map(list,zip(*A)))

def identity(n): return [[int(i==j) for j in range(n)] for i in range(n)]

rng=random.Random(202612281140)
stats={'dual_basis_blocks':0,'basis_annihilations':0,'literal_trilinear_coefficients':0,'torus_planes':0,'torus_entries':0,'contact_rational_triples':0,'mask_degree_partitions':0,'exact_uniform_exponent_ledgers':0,'border_uniform_exponent_ledgers':0}

for p in (2,3,5,7):
    for a,b in product(range(2,5),repeat=2):
        n=a*b
        for rep in range(3):
            # Columns are arbitrary dual basis input vectors obtained by invertible row shears.
            D=identity(n)
            for _ in range(8*n):
                i,j=rng.sample(range(n),2)
                v=rng.randrange(p)
                D[i]=[(x+v*y)%p for x,y in zip(D[i],D[j])]
            U=inv(D,p)
            assert U and matmul(U,D,p)==identity(n)
            for aa in range(1,a+1):
                for bb in range(1,b+1):
                    I=list(range(aa)); J=list(range(bb))
                    block=[i*b+j for i in I for j in J]
                    q=len(block); E=[D[k] for k in block]
                    sel=[]
                    for col in range(n):
                        cols=sel+[col]
                        if rank([[row[z] for z in cols] for row in E],p)>len(sel):
                            sel.append(col)
                        if len(sel)==q: break
                    assert len(sel)==q
                    invE=inv([[row[z] for z in sel] for row in E],p)
                    assert invE
                    V=matmul([[row[z] for z in sel] for row in D],invE,p)
                    assert [V[k] for k in block]==identity(q)
                    UV=matmul(U,V,p)
                    for i in range(n):
                        if i not in sel:
                            assert not any(UV[i]); stats['basis_annihilations']+=q
                    # Literal T restricted to A through V, Y,Z through physical block.
                    c=2
                    for t in range(q):
                        for j,k in product(J,range(c)):
                            for ell,i in product(range(c),I):
                                actual=V[i*b+j][t] if k==ell else 0
                                goal=int(k==ell and block[t]==i*b+j)
                                assert actual==goal
                                stats['literal_trilinear_coefficients']+=1
                    stats['dual_basis_blocks']+=1
            for q in range(1,n+1):
                W=[row[:q] for row in D]
                piv=[]
                for i in range(n):
                    if rank([W[z] for z in piv+[i]],p)>len(piv):
                        piv.append(i)
                    if len(piv)==q: break
                assert len(piv)==q
                B=matmul(W,inv([W[z] for z in piv],p),p)
                for i in range(n):
                    for j,k in enumerate(piv):
                        if B[i][j]!=0:
                            assert i>=k
                            if i==k: assert B[i][j]==1
                        if i in piv: assert B[i][j]==int(i==k)
                        stats['torus_entries']+=1
                stats['torus_planes']+=1

# Exact contact optimum for abstract rational logs, every positive u<2C.
for C in map(Q,range(1,21)):
    for i in range(1,8*int(C)):
        u=Q(i,4)
        g=[u,u,C]
        S=sum(g[i]*g[j] for i,j in ((0,1),(0,2),(1,2)))
        P=u*u*C
        t=[S-2*P/a for a in g]
        assert all(x>0 for x in t)
        r=[1/x for x in t]
        D=sum(r)-1/sum(1/x for x in r)
        theta=[(r[(j+1)%3]+r[(j+2)%3])/D for j in range(3)]
        assert theta[0]==theta[1]>0
        assert theta[0]<=1 and theta[2]<=1
        price=sum(x*y for x,y in zip(theta,g))
        assert price==S*S/(4*P)==2*u+(4*C-2*u)**2/(16*C)
        stats['contact_rational_triples']+=1
        # The Li row formula at symmetric exponents has inner exponent exactly 1.
        for n in (1,2,4,8):
            deg=[rng.randrange(1,10) for _ in range(n)]
            assert sum(Q(d)**(theta[1]/theta[0]) for d in deg)==sum(deg)
            stats['mask_degree_partitions']+=1

# Exact base-2 logarithmic arithmetic grid: crop uses a power of two,
# one to two bits below threshold, retaining >= a quarter of target side.
# exp2(x)-1 >= x/2 for x>=0 (ln 2 >= 1/2).
for A in range(2,151):
    for C in range(1,A//2+1):
        star=Q(A*C,A-C)
        B=star.numerator//star.denominator-1
        assert B>=0 and star-2 < B <= star-1
        if B==0:
            flatgap=Q(C-B)
            assert flatgap/2>=Q(1,32*C)
        else:
            logs=sorted((Q(A),Q(B),Q(C)),reverse=True)
            x,y,z=logs
            if z<=x*y/(x+y):
                price=x+y
                assert B<C
                assert C-B>=Q(1,6)
            else:
                price=(x*y+x*z+y*z)**2/(4*x*y*z)
                Delta=Q(A*B-C*(A+B))**2/(4*A*B*C)
                assert price==A+B+Delta
                assert Delta>=Q(1,16*C)
            assert (price-A-B)/2>=Q(1,32*C)
        # qcrop >= target/4 and excess >= qcrop/(32*C_bits).
        # C_bits=C_natural/ln2; ln2>=1/2 gives target/(256*C_natural).
        stats['exact_uniform_exponent_ledgers']+=1
        w=4*C-1 # qmask = c^4/2
        Delta=Q((4*C-w)**2,16*C)
        assert Delta==Q(1,16*C)
        assert Delta/4==Q(1,64*C)
        stats['border_uniform_exponent_ledgers']+=1

print(json.dumps(stats,sort_keys=True,indent=2))
