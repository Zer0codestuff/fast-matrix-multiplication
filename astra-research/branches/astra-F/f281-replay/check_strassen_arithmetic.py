"""Independent D786 arithmetic/normalization audit, rational only."""
from itertools import product
from fractions import Fraction as Q
import math
import json

# Original Strassen expressions, C transposed from output update to cyclic trace order.
U=((1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1))
V=((1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1))
W=((1,0,0,1),(0,1,0,-1),(0,0,1,1),(1,1,0,0),(-1,0,1,0),(0,0,0,1),(1,0,0,0))
base=list(zip(U,V,W))
I=(1,0,0,1)


def mm(x,y):
    a,b,c,d=x
    p,q,r,s=y
    return (a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s)


def tr(x):
    return x[0],x[2],x[1],x[3]


def det(x):
    return x[0]*x[3]-x[1]*x[2]


def inv(x):
    z=det(x)
    return tuple(Q(a,z) for a in (x[3],-x[1],-x[2],x[0]))


def sqf(x):
    return sum(a*a for a in x)


def act(gs):
    hs=list(map(inv,gs))
    return [tuple(mm(mm(gs[j],x),hs[(j+1)%3]) for j,x in enumerate(t)) for t in base]


def verify(tape):
    for a,b,c in product(range(4),repeat=3):
        expect=int(a%2==b//2 and b%2==c//2 and c%2==a//2)
        assert expect==sum(u[a]*v[b]*w[c] for u,v,w in tape)


def canon(v):
    u=next(x for x in v if x)
    return tuple(Q(x,u) for x in v)


def main():
    verify(base)
    gs=[]
    axes={(1,0),(0,1)}
    for M in product((-1,0,1),repeat=4):
        if abs(det(M))!=1: continue
        a,b,c,d=M
        col=(a,c),(b,d),(a-b,c-d)
        assert all(any(v) for v in col)
        dirs={canon(v) for v in col}
        if axes<=dirs and sorted(sum(x*x for x in z) for z in col)==[1,1,2]:
            gs.append(M)
    elliptic=0
    sym=0
    for A,B in product(gs,repeat=2):
        Q0=mm(A,inv(B))
        isog=mm(Q0,tr(Q0))==I
        signed_permutation=set(map(abs,Q0))<={0,1} and sum(bool(x) for x in Q0)==2
        assert isog==signed_permutation
        sym+=isog
    for M in gs:
        changed=act((M,M,M))
        verify(changed)
        assert changed[0]==(I,I,I)
        assert all(math.prod(sqf(x) for x in t)==4 for t in changed[1:])
        assert all(x.denominator==1 for t in changed for m in t for x in m)
        elliptic+=1
    # Change sign-bases and denominators independently through elementary SL2 shears.
    def up(x):return (1,x,0,1)
    def low(x):return (1,0,x,1)
    def chain(xs):
        a,b,c,d=xs
        return mm(mm(mm(mm(up(a),low(b)),up(c)),low(d)),up(Q(1,2)))
    t=math.sqrt(2/math.sqrt(3))
    exact=2*math.sqrt(2)+16/math.sqrt(3)
    dyadic=[]
    for n in (4,8,12,16,24):
        z=2**n
        x=chain([Q(round(v*z),z) for v in (t-1,1,1/t-1,-t)])
        assert det(x)==1
        Y=act((x,x,x))
        verify(Y)
        assert all(a.denominator&(a.denominator-1)==0 for w in Y for m in w for a in m)
        gap=sum(math.sqrt(math.prod(sqf(x) for x in term)) for term in Y)-exact
        assert gap>=-1e-14
        dyadic.append([n,gap])
    assert dyadic[-1][1]<1e-10
    print(json.dumps({'status':'PASS','integer_common_gauges':elliptic,
                      'special_factor_pairs_checked':len(gs)**2,
                      'signed_permutation_pairs':sym,'dyadic_gaps':dyadic,
                      'literal_Brent_checks':64*(1+elliptic+len(dyadic))},indent=2))


if __name__=='__main__':
    main()
