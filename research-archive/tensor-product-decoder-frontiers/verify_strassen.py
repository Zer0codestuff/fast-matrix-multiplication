#!/usr/bin/env python3
"""All-integer Strassen/Segre/footprint replays and rational gauge-price intervals."""
from itertools import combinations as choose, product
from collections import Counter
from fractions import Fraction as Q
import hashlib, json
from pathlib import Path

HERE=Path(__file__).resolve().parent
# Rows A_ij, B_jk, and transposed output W_ki.
F0=(
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,1,0,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,0,1,1)),
 ((0,0,0,1),(-1,0,1,0),(1,1,0,0)),
 ((1,1,0,0),(0,0,0,1),(-1,0,1,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
)
ROWS=(1,2,3,4,5,6,8,10,12,13,14,15,16,19,20,21,25,30,31,32,34)
def det(M):
    M=[list(map(int,l))for l in M]
    a=1; sign=1
    for i in range(len(M)-1):
        p=next((k for k in range(i,len(M)) if M[k][i]),None)
        if p is None: return 0
        if p!=i:
            M[p],M[i]=M[i],M[p];sign=-sign
        b=M[i][i]
        for j in range(i+1,len(M)):
            for k in range(i+1,len(M)):
                u,v=divmod(b*M[j][k]-M[j][i]*M[i][k],a)
                assert v==0
                M[j][k]=u
            M[j][i]=0
        a=b
    return sign*M[-1][-1]

def brent(T):
    for i,j,k in product(range(4),repeat=3):
        expect=int(i%2==j//2 and j%2==k//2 and k%2==i//2)
        assert sum(a[i]*b[j]*c[k] for a,b,c in T)==expect

def mm(A,B):
    return [sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2)]
def inv2(A):
    a,b,c,d=A; e=a*d-b*c
    assert e in (-1,1)
    return [e*d,-e*b,-e*c,e*a]
def wedge_test():
    pairs=list(choose(range(4),2));ds=[]
    for a,b in [(0,1),(1,2),(2,0)]:
        W=[]
        for (u,v),(x,y) in product(pairs,repeat=2):
            def term(i,j):
                A,B=F0[i],F0[j]
                return (A[a][u]*B[a][v]-A[a][v]*B[a][u])*(A[b][x]*B[b][y]-A[b][y]*B[b][x])
            W.append([term(i,j) for i,j in choose(range(7),2)])
        ds.append(det([W[i] for i in ROWS]))
    assert ds==[1,1,1]
    return ds

def rank(C,I,J):
    for n in range(min(len(I),len(J)),0,-1):
        for A in choose(I,n):
            for B in choose(J,n):
                if det([[C[i][j] for j in B] for i in A]):return n
    return 0

def neighbors(C,S):
    return tuple(sum(any(C[i][j] for i in range(4) if I>>i&1)
                     for j in range(7)) for I in range(16))[S]

def footprint(C,order):
    min_slack=4; H=Counter()
    for mask in range(128):
        outside=[j for j in range(7) if not mask>>j&1]
        L=[]
        for d in range(1,5):
            I=order[:d]
            dim=d-rank(C,I,outside)
            if dim>len(L):L.append(I[-1])
            assert dim==len(L)
        slack=mask.bit_count()-neighbors(C,sum(1<<l for l in L))
        H[slack]+=1
        min_slack=min(min_slack,slack)
    return min_slack,H

PREC=30
scale=10**PREC
def floor_root(a,b):
    # floor of a^(1/b), exact; use integer binary search with certified limits.
    if a<2 or b==1:return a
    lo=0;hi=1<<((a.bit_length()+b-1)//b)
    if pow(hi,b)<=a:return hi
    while lo+1<hi:
        m=(lo+hi)//2
        if pow(m,b)<=a:lo=m
        else:hi=m
    assert pow(lo,b)<=a<pow(hi,b)
    return lo

def pp(x,e):
    # Strictly enclosing except possibly at the lower endpoint; fully rational.
    assert x>0
    e=Q(e); x=Q(x)
    if e<0:
        x=1/x;e=-e
    a,b=e.numerator,e.denominator
    n=(pow(scale,b)*pow(x.numerator,a))//pow(x.denominator,a)
    m=floor_root(n,b)
    return Q(m,scale),Q(m+1,scale)

def gauge(C):
    V=[0,-1,1,1]; H=inv2(V)
    T=[(mm(H,a),b,mm(c,V))for a,b,c in F0]
    brent(T)
    A=list(zip(*(c for a,b,c in T)))
    S=[neighbors(A,i) for i in range(16)]
    assert S==[0,2,4,5,4,5,6,7,4,5,5,6,5,6,6,7]
    Tminor=Counter()
    for n in range(1,5):
        for I in choose(range(4),n):
            for J in choose(range(7),n):
                Tminor[abs(det([[A[i][j] for j in J] for i in I]))]+=1
    passes=sum(footprint(A,o)[0]>=0 for o in __import__('itertools').permutations(range(4)))
    assert passes==0
    D=json.loads((HERE/'gauge_tangent_coefficients.json').read_text())
    assert len(D)==178
    u=Q(294,100); l=Q(295,100); sigma=Q(3,2)
    assert Q(14)<pp(Q(2),u+(1-Q(11,100))*sigma)[0]
    for ii,(j,X,L) in enumerate(D):
        assert j==ii+22 and len(X)==4 and min(X)>0 and len(L)==15 and min(L)>=0
        b=Q(j,200); V=[Q(x,10**6) for x in X]
        for i,x in enumerate(V):
            assert Q(sum(t for m,t in enumerate(L,1) if m>>i&1),10**6)>=b*pp(x,b-1)[1]
        val=(1-b)*sum(pp(x,b)[1] for x in V)+sum(Q(t,10**6)*pp(s,1/b)[1] for t,s in zip(L,S[1:]))
        assert val<pp(Q(2),u+(1-b-Q(1,200))*sigma)[0]
    r=Q(12,7); n=[4,2,2,4]
    for m in range(1,16):
        if m.bit_count()==1:continue
        assert sum(pp(n[i],r)[1]for i in range(4)if m>>i&1)<pp(neighbors(C,m),r)[0]
    assert Q(12)>pp(Q(2),l+Q(5,8))[0]
    return {'ordered_coefficients':64,'gauge_footprint_orders_passing':passes,
            'gauge_square_minors':Tminor,'rational_tangents':len(D),
            'alternative_exponent_lt':'2.94','standard_exponent_gt':'2.95'}

def main():
    brent(F0); C=list(zip(*(c for a,b,c in F0))); tall=Counter()
    for n in range(1,5):
        for I in choose(range(4),n):
            for J in choose(range(7),n):
                tall[abs(det([[C[i][j] for j in J] for i in I]))]+=1
    assert tall=={0:186,1:143}
    slack,hist=footprint(C,(0,3,1,2))
    assert slack==0 and hist=={0:23,1:37,2:48,3:20}
    print(json.dumps({'strassen_ordered_coefficients':64,'compound_minors':wedge_test(),
                      'matrix_minors':tall,'footprint_slack':hist,'gauge':gauge(C)},sort_keys=True))
if __name__=='__main__':main()
