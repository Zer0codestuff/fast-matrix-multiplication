from itertools import product, permutations
from collections import Counter
import json

class Field:
    def __init__(self,p,prev=None):
        self.p=p;self.prev=prev
        if prev is None:
            self.order=p;self.deg=1
            self.zero=0;self.one=1;self.c=1;self.elt=list(range(p))
        else:
            self.order=prev.order**p;self.deg=prev.deg*p
            self.zero=(prev.zero,)*p
            self.one=(prev.one,)+(prev.zero,)*(p-1)
            self.c=(prev.zero,)*(p-1)+(prev.neg(prev.c),)
            self.elt=list(product(prev.elt,repeat=p)) if self.order<100 else None
    def add(self,a,b):
        if self.prev is None:return (a+b)%self.p
        return tuple(self.prev.add(x,y)for x,y in zip(a,b))
    def neg(self,a):
        if self.prev is None:return (-a)%self.p
        return tuple(self.prev.neg(x)for x in a)
    def mul(self,a,b):
        if self.prev is None:return a*b%self.p
        t=self.prev;p=self.p
        v=[t.zero]*(2*p-1)
        for i,j in product(range(p),repeat=2):v[i+j]=t.add(v[i+j],t.mul(a[i],b[j]))
        for k in range(2*p-2,p-1,-1):
            v[k-p]=t.add(v[k-p],t.mul(t.c,v[k]))
            v[k-p+1]=t.add(v[k-p+1],v[k])
        return tuple(v[:p])
    def power(self,a,n):
        z=self.one
        while n:
            if n&1:z=self.mul(z,a)
            a=self.mul(a,a);n>>=1
        return z
    def trace(self,a):
        b=a;s=a
        for _ in range(self.deg-1):b=self.power(b,self.p);s=self.add(s,b)
        return s
    def horner(self,cs,x):
        y=self.zero
        for u in cs[::-1]:y=self.add(self.mul(x,y),u)
        return y

def fixture(p):
    f0=Field(p);f=Field(p,f0);g=Field(p,f)
    assert f.trace(f.c)==f.one and g.trace(g.c)==g.one
    for z in f.elt:
        assert f.power(z,f.order)==z
        if z!=f.zero:assert f.power(z,f.order-1)==f.one
    coords=f.elt[:3]
    outcomes={tuple(f.horner(seed,x)for x in coords) for seed in product(f.elt,repeat=3)}
    assert len(outcomes)==f.order**3
    return dict(p=p,tower_degrees=[f.deg,g.deg],triple_outcomes=len(outcomes))

def factoradic():
    z=[]
    for digits in product(range(4),range(3),range(2)):
        pool=list(range(4));p=[pool.pop(i)for i in digits]+pool
        z.append(tuple(p))
    assert set(z)==set(permutations(range(4))) and len(z)==24
    return len(z)

def tail_budget():
    total=[0,0]
    for depth in range(64):
        for s in range(10):
            k=8*(depth+1)+s
            assert 4+20*(depth+1)-4*k==4-12*(depth+1)-4*s
            assert 4-12*(depth+1)-4*s<=-(depth+1)-s
            total[0]+=1
    return total[0]

print(json.dumps(dict(status='PASS',fixt=[fixture(2),fixture(3)],physical_permutations=factoradic(),tail_budget_cases=tail_budget()),indent=2))
