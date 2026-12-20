#!/usr/bin/env python3
"""Exact filtered integer banks for a nonmonic Strassen chart."""
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd
from random import Random

ZERO,ONE,X=(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(x,a):return tuple(x*y for y in a)
def mul(a,b):
    z=a[1]*b[1]/2
    return a[0]*b[0]-z,a[0]*b[1]+a[1]*b[0]-z
XI=(Q(-1),Q(-2))
assert mul(X,XI)==ONE
# Standard order A[00,01,10,11], B[00,01,10,11], C[00,01,10,11].
ST=( ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
     ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
     ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
     ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
     ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
     ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
     ((0,1,0,-1),(0,0,1,1),(1,0,0,0)) )
SRC=tuple(tuple(tuple(sc(z, (X if j%2==0 else ONE) if m==0 else
                                  (XI if j<2 else ONE) if m==1 else ONE)
                        for j,z in enumerate(f))for m,f in enumerate(g))for g in ST)

def check_brent():
    for i,j,k in product(range(4),repeat=3):
        u=ZERO
        for a,b,c in SRC:u=add(u,mul(mul(a[i],b[j]),c[k]))
        assert u==(int(i%2==j//2 and k==2*(i//2)+j%2),0)


def bez(a,b):
    if not b:return (abs(a),1 if a>=0 else -1,0)
    g,x,y=bez(b,a%b);return(g,y,x-(a//b)*y)

class Lattices:
    def __init__(self,D):
        self.pow=[ONE]
        for _ in range(D):self.pow.append(mul(self.pow[-1],X))
        self.bs=[(ONE,)]
        for j in range(1,D+1):
            v=ZERO;g=0;z=2**(j-1)
            for f in self.pow[1:j+1]:
                b=z*f[1];assert b.denominator==1
                g,s,t=bez(g,int(b));v=add(sc(s,v),sc(t,f))
            assert g==1 and v[1]==Q(1,z)
            self.bs.append((ONE,v))
            for f in self.pow[:j+1]:self.coord(j,f)
        self.h=0
        for j in range(D+1):
            pts=[c for c in (self.h,self.h+(1<<j)) if (2*c*c+c+1)%(2<<j)==0]
            assert len(pts)==1
            self.h=pts[0]
        self.m=[1]
        if D:self.m.append(self.h)
        for _ in range(2,D+1):
            z=-self.m[-1]-self.m[-2];assert z%2==0
            self.m.append(z//2)
        self.retract=[(1,)]
        for j in range(1,D+1):
            a,b=self.bs[j][1];q=a+b*self.h
            assert q.denominator==1
            self.retract.append((1,int(q)))
            for z,f in zip(self.m,self.pow[:j+1]):
                assert self.ell(j,self.coord(j,f))==z
    def ell(self,j,z):return sum(x*y for x,y in zip(self.retract[j],z))
    def coord(self,j,f):
        if j==0:
            assert not f[1];out=(f[0],)
        else:
            a,b=self.bs[j][1];y=f[1]/b;out=(f[0]-a*y,y)
        assert all(x.denominator==1 for x in out),(j,f,out)
        return tuple(map(int,out))
    def linmat(self,j,f):return tuple(self.coord(j+1,mul(f,b))for b in self.bs[j])
    def prodmat(self,j):return tuple(tuple(self.coord(2*j,mul(a,b))for b in self.bs[j])for a in self.bs[j])

class Blocks:
    def __init__(self,p):self.p=p;self.count=0;self.z=(0,)*4
    def red(self,v):return tuple(x%self.p if self.p else x for x in v)
    def lin(self,ts):
        out=[0]*4
        for f,z in ts:
            for i,x in enumerate(z):out[i]+=f*x
        return self.red(out)
    def prod(self,x,y):
        self.count+=1
        return self.red(tuple(sum(x[2*i+k]*y[2*k+j]for k in range(2))for i,j in product(range(2),repeat=2)))

def quadrants(A):
    n=len(A)//2
    return tuple(tuple(tuple(A[n*i+x][n*j+y]for y in range(n))for x in range(n))for i,j in product(range(2),repeat=2))
def join(T):
    n=len(T[0]);return tuple(tuple(T[2*(i//n)+j//n][i%n][j%n]for j in range(2*n))for i in range(2*n))

def execute(A,B,p,D):
    L=Lattices(3*D);R=Blocks(p)
    maps=tuple(tuple(tuple(tuple(L.linmat(j,f)for f in v)for v in s)for s in SRC)for j in range(3*D))
    P=L.prodmat(D)
    def rec(A,B,j):
        k=len(A)//2
        if not k:
            u,v=A[0][0],B[0][0]
            w=[(P[x][y],R.prod(a,b))for x,a in enumerate(u)for y,b in enumerate(v)]
            return ((tuple(R.lin((M[c],z)for M,z in w)for c in range(len(L.bs[2*D]))),),)
        A=quadrants(A);B=quadrants(B);W=[]
        def enc(K,coeff):
            return tuple(tuple(tuple(R.lin((coeff[q][d][c],z)for q,Q0 in enumerate(K)
                                               for d,z in enumerate(Q0[x][y]))for c in range(len(L.bs[j+1])))
                               for y in range(k))for x in range(k))
        for a,b,_ in maps[j]:W.append(rec(enc(A,a),enc(B,b),j+1))
        g=3*D-j-1
        return join(tuple(tuple(tuple(tuple(R.lin((maps[g][s][2][q][d][c],z)
                                               for s,G in enumerate(W)for d,z in enumerate(G[x][y]))
                                           for c in range(len(L.bs[g+1])))
                                     for y in range(k))for x in range(k))for q in range(4)))
    V=rec(tuple(tuple((z,)for z in row)for row in A),tuple(tuple((z,)for z in row)for row in B),0)
    out=tuple(tuple(R.lin(zip(L.retract[3*D],z))for z in row)for row in V)
    assert R.count==4*7**D
    return out,R.count

def theory_lattice(D):
    C=Lattices(D)
    for g in range(D+1):
        for h in range(D+1-g):
            for a,b in product(C.bs[g],C.bs[h]): C.coord(g+h,mul(a,b))
    return max(abs(z).bit_length()for r in C.retract for z in r)

def main():
    check_brent();r=Random(2357231);case=[]
    for D,p in product((1,2,3),(0,2,3,7,8)):
        n=1<<D
        A,B=(tuple(tuple(tuple(r.randrange(-6,7)for _ in range(4))for _ in range(n))for _ in range(n))for _ in range(2))
        W,c=execute(A,B,p,D);R=Blocks(p)
        Z=tuple(tuple(R.lin((1,R.prod(A[i][k],B[k][j]))for k in range(n))for j in range(n))for i in range(n))
        assert W==Z,(D,p)
        case.append((n,p,c))
    h=theory_lattice(45)
    print(json.dumps({'Brent':64,'noncommuting_block_cases':case,'lattice_depth_through':45,'largest_functional_bits':h},sort_keys=True, indent=2))
if __name__=='__main__':main()
