"""Exact integral convolution-projection Koszul determinants and degree ledger."""
from itertools import combinations
from math import comb,gcd
from fractions import Fraction

def matrix(a,b):
    q=a+b-1;p=a-1
    src=list(combinations(range(q),p))
    tgt=list(combinations(range(q),p+1))
    row={s:i for i,s in enumerate(tgt)}
    A=[[0]*(b*len(src)) for _ in range(a*len(tgt))]
    for j in range(b):
        for v,S in enumerate(src):
            for i in range(a):
                z=i+j
                if z not in S:
                    o=tuple(sorted((z,*S)))
                    A[i*len(tgt)+row[o]][j*len(src)+v]=(-1)**sum(x<z for x in S)
    assert len(A)==len(A[0])
    return A

def determinant(A):
    A=[row[:] for row in A]; n=len(A)
    sig=prev=1
    for j in range(n-1):
        p=next((k for k in range(j,n) if A[k][j]),None)
        if p is None: return 0
        if p!=j:
            A[p],A[j]=A[j],A[p]; sig=-sig
        diag=A[j][j]; row=A[j]
        for k in range(j+1,n):
            v=A[k][j]
            out=A[k]
            if diag==prev and not v: continue
            for z in range(j+1,n):
                num=diag*out[z]-v*row[z]
                assert num%prev==0
                out[z]=num//prev
            out[j]=0
        prev=diag
    return sig*A[-1][-1]

def degree(a,b):
    q=a+b-1;p=a-1;D=comb(q-1,p)
    for t in (1,2,3,4,5,7,9,12):
        src=b*t*comb(q-1,p-1)
        dst=a*t*comb(q-1,p)
        det=dst-src
        x=q*t*comb(q-2,p-1)-src
        y=dst-q*t*comb(q-2,p-1)
        assert det==t*D==x+y
        assert Fraction(x,D)==Fraction(t*(a-1),a+b-2)
        assert (x % D == 0) == (t % ((a+b-2)//gcd(a-1,b-1)) == 0)
    return D,Fraction(a-1,a+b-2)

if __name__=='__main__':
    for a,b in ((2,2),(2,3),(3,2),(2,4),(2,5),(3,4),(4,3),(3,5),(4,5),(5,4)):
        A=matrix(a,b)
        d=determinant(A)
        assert abs(d)==1
        D,div=degree(a,b)
        print(f'{a}x{b}: size={len(A)} det={d:+d} Chow deg={D} first det / Chow deg per t = {div}',flush=True)
