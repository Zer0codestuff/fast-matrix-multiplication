#!/usr/bin/env python3
from decimal import Decimal as D, localcontext
from itertools import product
from random import Random

def ranklog(a,b,c):
    x,y,z=sorted((a,b,c),reverse=True)
    if x+y==0 or z*(x+y)<=x*y: return x+y
    return (x*y+x*z+y*z)**2/(4*x*y*z)

def curvature(c,t): return max(D(0), c-t/4)**2/c if c else D(0)

def numeric():
    with localcontext() as ctx:
        ctx.prec=52
        logs={d:D(d).ln() for d in range(1,43)}
        total=curved=0
        for A,B,H in product(logs,repeat=3):
            a,b,c=logs[A],logs[B],logs[H]
            left=ranklog(a,b,c)-a-b
            right=curvature(c,a+b)
            assert left+D('1e-45')>=right,(A,B,H,left,right)
            curved+=right>0
            total+=1
        print("dense fixed-format logarithmic checks",total,"positive target gap",curved)

def matrix(q):
    vertices=list(product(range(q),repeat=2))
    M=[[int(y==(a*x+b)%q) for x,y in vertices] for a,b in vertices]
    gram=0
    for i,j in product(range(q*q),repeat=2):
        centered=[(q*u-1)*(q*v-1) for u,v in zip(M[i],M[j])]
        assert sum(centered)==q*q*(q*(i==j)-(vertices[i][0]==vertices[j][0]))
        gram+=1
    return M,gram

def powers(M,h):
    n=len(M)
    V=list(product(range(n),repeat=h))
    return [[int(all(M[i][j] for i,j in zip(I,J))) for J in V] for I in V]

def check_rows(m,rows,d,h):
    tally=[sum(m[i][j] for i in rows) for j in range(len(m[0]))]
    assert len(rows)*tally.count(len(rows))<=d**h
    e=0
    for k,c in enumerate(sorted(tally,reverse=True),start=1):
        e+=c
        # The maximum edge count for k columns is attained by these k.
        assert e**3<=(8*d)**h*(len(rows)*k)**2
    return len(tally)

def main():
    numeric()
    for q in (2,3,5,7,11):
        M,n=matrix(q)
        print("centered Gram q",q,"integer entries",n)
    rng=Random(353777)
    for q,h,nrandom in ((2,2,None),(3,2,1000),(2,3,1000),(5,1,1000)):
        m=powers(matrix(q)[0],h)
        dim=len(m)
        samples=checks=0
        for rows in ([i for i in range(dim) if (bits>>i)&1] for bits in range(1,1<<dim)) if nrandom is None else (rng.sample(range(dim),rng.randrange(1,dim+1)) for _ in range(nrandom)):
            checks+=check_rows(m,rows,q,h)
            samples+=1
        print("rectangle q,H",q,h,"row supports",samples,"all col cardinalities",checks)
    print("ALL PASS")
if __name__=="__main__": main()

