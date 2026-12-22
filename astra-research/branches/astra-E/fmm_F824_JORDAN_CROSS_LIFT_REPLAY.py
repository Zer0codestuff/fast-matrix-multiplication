#!/usr/bin/env python3
"""Integer symbol coefficient audit of the Jordan-cross lifting identities."""
from itertools import combinations,product
from collections import defaultdict

a,b,c,d=[tuple(int(i==j) for i in range(4)) for j in range(4)]
z=(0,)*4
E=list(combinations(range(4),2))
def wedge(A,B):return tuple(A[i]*B[j]-A[j]*B[i]for i,j in E)
def vadd(A,B):return tuple(x+y for x,y in zip(A,B))
def smul(x,A):return tuple(x*y for y in A)
def K(v,w):return (vadd(wedge(a,v),wedge(c,w)),vadd(wedge(b,v),wedge(d,w)))
def lift(P1,R1,P2,R2):return (-P2,P1,-R2,R1),(-R2,R1,0,0)
def minus(X,Y):return vadd(X,smul(-1,Y))
def jordan(D):
    p,q,r,s=D
    return (r,s,0,0)
def ident(pair):
    (D,E)=pair
    X,Y=jordan(D),jordan(E)
    P,Q,R,S=D; p,q,r,s=E
    I=vadd(a,d)
    assert (vadd(wedge(D,b),wedge(X,I)),vadd(wedge(E,b),wedge(Y,I)))==K(*lift(P-S,R,p-s,r))
    assert (vadd(wedge(D,a),wedge(X,c)),vadd(wedge(E,a),wedge(Y,c)))==K(*lift(-Q,-S,-q,-s))
    for k in (a,b):
        W,V=wedge(X,k),wedge(Y,k)
        w=W[0];v=V[0]
        assert (W,V)==K((-v,w,0,0),z)
if __name__=='__main__':
    check_number=0
    for s in product((-1,0,1),repeat=8):
        ident((s[:4],s[4:]))
        check_number+=1
    print('PASS',check_number,'exact integer Jordan-pair specializations; identities linear, includes coefficient basis.')
