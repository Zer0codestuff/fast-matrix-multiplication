from fractions import Fraction as F
from itertools import product
from math import lcm
U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
C=[[1,0,0,1],[0,1,0,-1],[0,0,1,1],[1,1,0,0],[-1,0,1,0],[0,0,0,1],[1,0,0,0]]
def M(x): return [x[:2],x[2:]]
def flat(x):return x[0]+x[1]
def mm(x,y):return [[sum(a*b for a,b in zip(u,v)) for v in zip(*y)] for u in x]
def inv(x):
    (a,b),(c,d)=x; D=a*d-b*c
    return [[F(d,D),F(-b,D)],[F(-c,D),F(a,D)]]
def vv(x):
    if not x:return F(10**9)
    b=n=0;a=x.numerator;c=x.denominator
    while a%2==0:b+=1;a//=2
    while c%2==0:n+=1;c//=2
    return F(b-n)
def base(y,z):
    G=[[[1,F(1,2)],[0,u]] for u in (y,z,y)]
    H=[inv(a) for a in G]
    return [[flat(mm(mm(G[j],M(tv[j])),H[(j+1)%3])) for j in range(3)] for tv in zip(U,V,C)]
def case(y,z):
    out=[]
    rows=[]
    for a,b,c in base(y,z):
        q=sum(x*x for x in a)*sum(x*x for x in b)
        norms=sum(map(abs,c))
        vals=[vv(x)+vv(q)/2 for x in c]
        v=vv(norms)+vv(q)/2
        out.append((q,norms,min(vals),v))
        rows.append([sum(map(abs,a))*sum(map(abs,b))*abs(x) for x in c])
    den=lcm(*(x.denominator for rr in rows for x in rr));m=sum(map(sum,rows))/4
    return out,den*m,max(map(max,rows))/m
for y,z in [(F(127,121),F(61,68)),(F(1),F(1)),(F(10,9),F(13,14)),(F(887,798),F(89,96))]:
    print(y,z,case(y,z))
