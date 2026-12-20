#!/usr/bin/env python3
"""Independent fixed 2D integral arithmetic, primitive scalar descent."""
from itertools import product
import json
from random import Random
from replay import ST,Blocks,quadrants,join,bez

ONE,W=(1,0),(0,1)
def mul(a,b):
    z=a[1]*b[1]
    return a[0]*b[0]-2*z,(a[0]+a[1])*(b[0]+b[1])-a[0]*b[0]
def pwr(z,h):
    u=ONE
    for _ in range(h):u=mul(u,z)
    return u
# multiply the original source factors by omega.  omega*theta=-1,
# omega*theta^-1=-omega^2=2-omega. Decoder also gets omega.
SRC=[tuple(tuple(tuple(w*c for c in ((-1,0)if m==0 and j%2==0 else
                                     (2,-1)if m==1 and j<2 else W))
                  for j,w in enumerate(f))for m,f in enumerate(g))for g in ST]

def check_brent():
    for i,j,k in product(range(4),repeat=3):
        u=[mul(mul(a[i],b[j]),c[k])for a,b,c in SRC]
        want=pwr(W,3)if i%2==j//2 and k==2*(i//2)+j%2 else (0,0)
        assert tuple(map(sum,zip(*u)))==want

def execute(A,B,p,D):
    R=Blocks(p)
    def lin(cs,z):
        return (
          R.lin((d,t)for (a,b),(x,y)in zip(cs,z)for d,t in ((a,x),(-2*b,y))),
          R.lin((d,t)for (a,b),(x,y)in zip(cs,z)for d,t in ((b,x),(a+b,y))))
    def mm(A,B):
        k=len(A)//2
        if not k:
            a,b=A[0][0];c,d=B[0][0]
            u,v,w=R.prod(a,c),R.prod(b,d),R.prod(R.lin(((1,a),(1,b))),R.lin(((1,c),(1,d))))
            return (((R.lin(((1,u),(-2,v))),R.lin(((1,w),(-1,u)))),),)
        A=quadrants(A);B=quadrants(B);E=[]
        def enc(Q,co):return tuple(tuple(lin(co,[q[i][j]for q in Q])for j in range(k))for i in range(k))
        for a,b,c in SRC:E.append(mm(enc(A,a),enc(B,b)))
        return join(tuple(tuple(tuple(lin([s[2][q]for s in SRC],[e[i][j]for e in E])for j in range(k))
                                for i in range(k))for q in range(4)))
    A0,B0=(tuple(tuple((z,R.z)for z in row)for row in G)for G in (A,B));C=mm(A0,B0)
    assert R.count==3*7**D
    a,b=pwr(W,3*D);g,x,y=bez(a,b);assert g==1 and x*a+y*b==1
    Z=tuple(tuple(R.lin(((x,u),(y,v)))for u,v in row)for row in C)
    for i,j in product(range(len(Z)),repeat=2):assert C[i][j]==(R.lin(((a,Z[i][j]),)),R.lin(((b,Z[i][j]),)))
    return Z,R.count

def main():
    check_brent();r=Random(2357231);case=[]
    for D,p in product((1,2,3,4),(0,2,3,7,8)):
        n=1<<D
        A,B=(tuple(tuple(tuple(r.randrange(-6,7)for _ in range(4))for _ in range(n))for _ in range(n))for _ in range(2))
        W,c=execute(A,B,p,D);R=Blocks(p)
        Z=tuple(tuple(R.lin((1,R.prod(A[i][k],B[k][j]))for k in range(n))for j in range(n))for i in range(n))
        assert W==Z,(D,p)
        case.append((n,p,c))
    V=[pwr((0,1),3*d)for d in range(1,151)]
    assert all(bez(*v)[0]==1 for v in V)
    print(json.dumps({'Brent':64,'noncommuting_block_cases':case,'primitive_powers_through':len(V)},sort_keys=True, indent=2))
if __name__=='__main__':main()
