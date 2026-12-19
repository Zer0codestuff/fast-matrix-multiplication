#!/usr/bin/env python3
"""Check word algebras and matrix-unit lifting over truncated DVRs."""
from itertools import product
from random import Random
import json
from slack import rr


def span(gens,p):
    N=len(gens[0]); cols=N*N
    flat=lambda A:[a for r in A for a in r]
    mat=lambda v:[v[i:i+N]for i in range(0,cols,N)]
    basis=[flat([[int(i==j)for j in range(N)]for i in range(N)])]
    while True:
        candidates=basis+[flat(mul(mat(x),A,p)) for x in basis for A in gens]
        next_basis,piv=rr(candidates,cols,p)
        if len(piv)==len(basis):return len(basis)
        basis=next_basis


def mul(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)]for row in A]


def block(A,v,w,q):
    N=len(A)
    return [[A[i%N][j%N]if (i//N,j//N)==(v,w)else 0
             for j in range(q*N)]for i in range(q*N)]


def lifting(p,D,n=3):
    R=Random(55019+p+D);mod=p**D
    # Use Z/p^D as a faithful finite analog for the lifting argument;
    # reductions are over F_p, and the proof is not tied to char zero.
    add=lambda A,B:[[ (x+y)%mod for x,y in zip(r,s)]for r,s in zip(A,B)]
    scal=lambda a,A:[[a*x%mod for x in row]for row in A]
    mm=lambda A,B:mul(A,B,mod)
    unit=lambda i,j:[[int((u,v)==(i,j))for v in range(n)]for u in range(n)]
    I=[[int(i==j)for j in range(n)]for i in range(n)]
    Z=[[0]*n for _ in range(n)]
    rnd=lambda A:add(A,[[p*R.randrange(mod//p)for _ in range(n)]for _ in range(n)])
    def inv_near(A,E):
        # A is in corner E and equals E mod p.
        N=add(E,scal(-1,A));res=E;power=E
        for _ in range(1,D):
            power=mm(power,N);res=add(res,power)
        assert mm(res,A)==mm(A,res)==E
        return res
    def idem(A,E):
        # (2A−E)^2 is E mod p; invert the square with geometric series.
        for j in range(D):
            d=add(mm(A,A),scal(-1,A))
            if d==Z:break
            t=add(scal(2,A),scal(-1,E))
            ti=mm(t,inv_near(mm(t,t),E))
            A=add(A,scal(-1,mm(d,ti)))
        assert mm(A,A)==A
        return A
    e0=idem(rnd(unit(0,0)),I)
    P=add(I,scal(-1,e0))
    a=mm(mm(P,rnd(unit(1,1))),P)
    e1=idem(a,P)
    e2=add(P,scal(-1,e1))
    xx=mm(mm(e1,rnd(unit(1,0))),e0)
    yy=mm(mm(e0,rnd(unit(0,1))),e1)
    yy=mm(inv_near(mm(yy,xx),e0),yy)
    assert mm(yy,xx)==e0 and mm(xx,yy)==e1
    units={(0,0):e0,(1,1):e1,(1,0):xx,(0,1):yy,(2,2):e2}
    count=0
    for (i,j),A in units.items():
        assert [[x%p for x in row]for row in A]==unit(i,j)
        for (k,l),B in units.items():
            assert mm(A,B)==(units.get((i,l),Z)if j==k else Z)
            count+=1
    assert add(add(e0,e1),e2)==I
    return count


def run():
    measurements=[]; pairs=0
    I=[[1,0],[0,1]];J=[[0,1],[0,0]]
    models={"scalar_square":[I],"local_jordan":[I,J],
            "full_two_by_two":[I,J,[[0,0],[1,0]]],
            "upper_triangular":[I,J,[[1,0],[0,0]]]}
    expected={"scalar_square":1,"local_jordan":2,
              "full_two_by_two":4,"upper_triangular":3}
    for p in (2,3,7):
        for D in (2,3,5,8):pairs+=lifting(p,D)
        for name,gens in models.items():
            assert span(gens,p)==expected[name]
            for w in (1,2,3):
                G=[block(A,i,j,w)for A,i,j in product(gens,range(w),range(w))]
                d=span(G,p);assert d==w*w*expected[name]
                measurements.append(dict(field=p,base=name,width=w,dimension=d))
    return dict(word_systems=len(measurements),matrix_unit_products_checked=pairs,
                characteristic_models=[2,3,7],truncation_depths=[2,3,5,8],
                individual_word_algebra_dimensions=measurements)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
