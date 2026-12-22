#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools,json

def elt(a=0,b=0,c=0): return tuple(map(Q,(a,b,c)))
zero,one,y=elt(),elt(1),elt(0,1)
a=elt(5,1)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def scale(a,c):return tuple(x*c for x in a)
def mul(a,b):
    v=[Q(0)]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    for i in [4,3]:
        w=v[i]
        for j,c in enumerate((-91,-63,-14)):v[i-3+j]+=w*c
    return tuple(v[:3])
def powa(a,e):
    b=one
    for _ in range(e):b=mul(a,b)
    return b
def inv(a):
    rows=[list(r)+[Q(i==0)] for i,r in enumerate(zip(*(mul(a,e) for e in [one,y,elt(0,0,1)])))]
    for i in range(3):
        j=next(j for j in range(i,3) if rows[j][i])
        rows[i],rows[j]=rows[j],rows[i]
        w=rows[i][i];rows[i]=[x/w for x in rows[i]]
        for k in range(3):
            if k!=i:
                w=rows[k][i];rows[k]=[x-w*z for x,z in zip(rows[k],rows[i])]
    b=tuple(row[-1] for row in rows)
    assert mul(a,b)==one
    return b
def vp(x,p):
    if not x:return float('inf')
    u,v=x.numerator,x.denominator
    j=0
    while u%p==0:u//=p;j+=1
    while v%p==0:v//=p;j-=1
    return j
def w(a):return min(3*vp(c,7)+i for i,c in enumerate(a))
def f(r):return add(add(add(powa(r,3),neg(mul(r,r))),scale(r,-2)),one)
def df(r):return add(add(scale(mul(r,r),3),scale(r,-2)),elt(-2))
roots=[a,add(powa(a,3),scale(a,-3)),add(add(powa(a,5),scale(powa(a,3),-5)),scale(a,5))]
assert len(set(roots))==3
assert all(f(r)==zero and w(add(r,elt(-5)))==1 and w(df(r))==2 for r in roots)
for p in (2,3):
    assert all((u**3-u**2-2*u+1)%p for u in range(p))
bases=[]
for i in range(3):
    b,c=[r for j,r in enumerate(roots) if j!=i]
    coeff=list(map(lambda t:mul(inv(df(roots[i])),t),(mul(b,c),neg(add(b,c)),one)))
    for j,r in enumerate(roots):
        v=add(coeff[0],add(mul(coeff[1],r),mul(coeff[2],powa(r,2))))
        assert v==(one if i==j else zero)
    assert min(w(t) for t in coeff)==-2
    bases.append(coeff)

components=0; table=[]
for h in range(1,6):
    for ids in itertools.product(range(3),repeat=h-1):
        m=float('inf')
        for exps in itertools.product(range(3),repeat=h-1):
            term=one
            for i,j in zip(ids,exps):term=mul(term,bases[i][j])
            m=min(m,min(vp(c,7) for c in term))
        # ceil(2(h−1)/3), with no floor-sign ambiguity in the reported count.
        assert -m==(2*(h-1)+2)//3
        components+=1
    table.append(dict(h=h,field_rank=5*3**(h-1),local23_rank=2*3**h,
                      separated_optimal_p7_depth=(2*(h-1)+2)//3))

primary=[]
cnt=[1]
for h in range(1,100):
    new=[0]*(len(cnt)+2)
    for i,v in enumerate(cnt):
        for j in range(3):new[i+j]+=v
    cnt=new
    N=3**h
    assert sum(cnt)==N
    value=max((3*N-2*sum(cnt[:m])-sum(cnt[2*m-1:]),m) for m in range(1,len(cnt)+1))
    if h>=3: assert value[0]>2*N
    if h<=15: primary.append(dict(h=h,radical_lower=value[0],m=value[1],binary_rank=2*N))

print(json.dumps(dict(status='PASS',lattice_components=components,values=table,
                      exact_radical_count_past_two_h3_to_h99=True,radical=primary),indent=2))
