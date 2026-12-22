from fractions import Fraction as F
from itertools import product
from math import lcm,isqrt
from collections import Counter
import json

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
    if not x:return float('inf')
    a=abs(x.numerator);c=x.denominator
    return (a&-a).bit_length()-(c&-c).bit_length()
def base(y,z):
    G=[[[1,F(1,2)],[0,u]] for u in (y,z,y)]
    H=[inv(a) for a in G]
    return [[flat(mm(mm(G[j],M(tv[j])),H[(j+1)%3])) for j in range(3)] for tv in zip(U,V,C)]
def perm(a,p,q):
    return [a[(i^p)*2+(j^q)] for i,j in product(range(2),repeat=2)]
def state(term,g):
    a,b,c=term
    p,q=g//2,g%2
    return perm(a,p,0),perm(b,0,q),perm(c,q,p)
def brent(bank,n):
    for ij,jk,ki in product(range(n*n),repeat=3):
        q=sum(a[ij]*b[jk]*c[ki] for a,b,c in bank)
        assert q==int(ij%n==jk//n and jk%n==ki//n and ki%n==ij//n)
    return (n*n)**3
def kron(a,b):
    return [a[i//2*2+j//2]*b[i%2*2+j%2] for i,j in product(range(4),repeat=2)]
def roots(q,scale=10**22):
    t=isqrt((scale*scale*q.numerator)//q.denominator)
    u=F(t,scale);v=F(t+1,scale)
    assert u*u<=q<v*v
    return u,v

def main():
    bank=base(F(127,121),F(61,68))
    assert len(bank)==7
    n1=sum(brent([state(t,g) for t in bank],2) for g in range(4))
    n2=brent([tuple(kron(x,y) for x,y in zip(state(u,2),state(v,g)))
              for u,g in zip(bank,(1,0,3,2,2,0,1)) for v in bank],4)

    groups=Counter()
    lows=[]; highs=[]
    J=1
    for u,v,w in bank:
        q=sum(x*x for x in u)*sum(x*x for x in v)
        absw=list(map(abs,w)); L=sum(absw)
        qv=F(vv(q),2)
        va=min(qv+vv(x) for x in absw if x)
        vs=qv+vv(L)
        groups[q,L,va,vs]+=1
        lo,hi=roots(q)
        lows.append([x*lo for x in absw]); highs.append([x*hi for x in absw])
        J=lcm(J,*(q.denominator*x.denominator for x in absw))
    J*=4
    got=list(groups.items())
    assert [n for _,n in got]==[1,4,2]
    assert [q[2] for q,_ in got]==[-2,-3,-4]
    assert [q[3] for q,_ in got]==[-1,-3,-4]
    group_valuations=[q[3]+vv(F(n)) for q,n in got]
    assert group_valuations==[-1,-1,-3]
    assert group_valuations.count(min(group_valuations))==1
    mval=min(group_valuations)-2
    assert min(q[2] for q,n in got)==-4 and mval==-5
    ml=sum(map(sum,lows))/4; mh=sum(map(sum,highs))/4
    assert F('4.470366719819')<ml<mh<F('4.470367')
    assert max(map(max,highs))/ml<F(453,1000)
    row_min=min(map(sum,zip(*lows)));row_max=max(map(sum,zip(*highs)))
    assert (row_max-row_min)/ml<F(838,1000)
    print(json.dumps(dict(status='PASS',one_level_Brent=n1,nonuniform_two_level_Brent=n2,
                          groups=[dict(q=str(q),sum_abs_w=str(L),count=n,atom_min_v2=str(va),
                                       group_v2=str(vs+vv(F(n)))) for (q,L,va,vs),n in got],
                          exact_m_v2=str(mval),scaled_mean_v2=str(mval+4),J=J,
                          true_m_bounds=[str(ml),str(mh)],
                          true_m_midpoint=float((ml+mh)/2)),indent=2))
if __name__=='__main__':main()
