from fractions import Fraction as F
from itertools import product
from random import Random
import json

def add(p,q): return tuple(x+y for x,y in zip(p,q))
def dot(p,q): return sum(x*y for x,y in zip(p,q))
def sides(p): return tuple((sum(p)-2*x)/2 for x in p)
def modes(a): return tuple(sum(a)-x for x in a)
def tri(p): return 2*max(p)<=sum(p)
def harm(r):
    return 1/sum(1/x for x in r) if all(r) else F(0)
def D(r): return sum(r)-harm(r)
def score(a):
    x,y,z=sorted(a,reverse=True)
    if not z or z*(x+y)<=x*y: return x+y
    return (x*y+x*z+y*z)**2/(4*x*y*z)
def gauge(v):
    return score(sides(v)) if tri(v) else max(v)

def repair(p,q):
    p,q=list(p),list(q)
    i=max(range(3),key=p.__getitem__)
    j,k=[i0 for i0 in range(3) if i0!=i]
    d=p[i]-p[j]-p[k]
    if d<=0: return tuple(p),tuple(q)
    L=q[j]+q[k]-d
    lo=max(F(0),L-q[k])
    hi=min(L,q[j])
    assert L>=q[i] and lo<=hi
    if tri(q):
        lo=max(lo,(L-q[i])/2)
        hi=min(hi,(L+q[i])/2)
        assert lo<=hi
    jnext=(lo+hi)/2
    knext=L-jnext
    p[j]+=q[j]-jnext
    p[k]+=q[k]-knext
    q[j],q[k]=jnext,knext
    assert tri(p)
    return tuple(p),tuple(q)

grads=0
for r0 in product(range(1,20),repeat=3):
    r=tuple(map(F,r0))
    h=harm(r)
    p=tuple(1-(h/x)**2 for x in r)
    assert dot(p,r)==D(r)
    assert gauge(p)==1
    assert all(0<=x<=1 for x in p)
    grads+=1

rng=Random(31183)
repairs=dual=0
for it in range(12000):
    a=tuple(F(rng.randrange(1,10),rng.randrange(1,5)) for _ in range(3))
    g=modes(a)
    p=tuple(x*F(rng.randrange(17),16) for x in g)
    q=tuple(x-y for x,y in zip(g,p))
    if not tri(p) and not tri(q): dual+=1
    rho,delta,mu=gauge(p),gauge(q),max(p)
    p1,q1=repair(p,q)
    q1,p1=repair(q1,p1)
    assert tri(p1) and tri(q1) and add(p1,q1)==g
    assert gauge(p1)<=rho and gauge(q1)<=delta and max(p1)<=mu
    assert add(sides(p1),sides(q1))==a
    repairs+=1

bins=0
for j in range(1000):
    config=[F(rng.randrange(1,17),16) for _ in range(8)]
    gam=F(rng.randrange(4,17),4)
    tau=gam+F(rng.randrange(1,17),4)
    x=tau-gam
    def support(u):
        return min(s*u+F(i,8) for i,s in enumerate(config))
    val=gam+support(x)
    for it in range(50):
        u=tau*F(it,49)
        assert min(gam,tau-u)+support(u)<=val
        bins+=1

a=(F(2),F(1),F(1))
inner=(F(1,2),)*3
outer=tuple(x-y for x,y in zip(a,inner))
assert score(a)==F(25,8)
assert score(inner)==F(9,8) and score(outer)==F(49,24)
assert 1+score(outer)==F(73,24)
assert score(inner)+score(outer)==F(19,6)
r=(F(4,5),F(4),F(4))
assert dot(modes(outer),r)==score(outer)*D(r)
print(json.dumps({"bin_bounds":bins,"double_repairs":dual,
  "gradient_supports":grads,"triangle_repairs":repairs,
  "witness":["25/8","73/24","19/6"]},sort_keys=True,indent=2))
