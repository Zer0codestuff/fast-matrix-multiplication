#!/usr/bin/env python3
from itertools import product
from collections import Counter
import json
class FE:
 def __init__(self,p,f):
    self.p=p;self.f=tuple(f);self.D=len(f)-1;self.Q=p**self.D
    self.digit=[self.unpack(x) for x in range(self.Q)]
    self.zero=0; self.one=1
 def unpack(self,x):
    return tuple((x//self.p**i)%self.p for i in range(self.D))
 def pack(self,v):
    return sum((x%self.p)*self.p**i for i,x in enumerate(v))
 def plus(self,x,y):return self.pack(a+b for a,b in zip(self.digit[x],self.digit[y]))
 def neg(self,x):return self.pack(-a for a in self.digit[x])
 def sub(self,x,y):return self.plus(x,self.neg(y))
 def mul(self,x,y):
    p=self.p;n=self.D
    S=[0]*(2*n-1)
    for i,a in enumerate(self.digit[x]):
        for j,b in enumerate(self.digit[y]):S[i+j]+=a*b
    for i in range(2*n-2,n-1,-1):
        for j in range(n):S[i-n+j]-=S[i]*self.f[j]
    return self.pack(S[:n])
 def exp(self,x,k):
    y=1
    while k:
        if k&1:y=self.mul(y,x)
        x=self.mul(x,x);k>>=1
    return y
 def inv(self,x):
    assert x
    y=self.exp(x,self.Q-2)
    assert self.mul(x,y)==1
    return y
 def trace(self,x,q,d):
    y=0
    for _ in range(d):
        y=self.plus(x,y);x=self.exp(x,q)
    assert self.exp(y,q)==y
    return y
 def unit(self):
    for x in range(1,self.Q):self.inv(x)
def one(p,f,q):
    E=FE(p,f); E.unit()
    d=0;t=E.Q
    while t>1:t//=q;d+=1
    assert q**d==E.Q and d>=3
    K=[x for x in range(E.Q) if E.exp(x,q)==x]
    assert len(K)==q
    H=[x for x in range(1,E.Q) if E.trace(x,q,d)==1]
    assert len(H)==q**(d-1)
    pair=None
    for x in H:
        for y in H:
            t=E.plus(x,y)
            if not t or x==y:continue
            z=E.mul(E.mul(x,y),E.inv(t))
            if z in H and z not in (x,y):
                assert E.plus(E.inv(x),E.inv(y))==E.inv(z)
                pair=(x,y,z);break
        if pair:break
    assert pair
    def norm(x):return min(E.mul(x,u) for u in K if u)
    P0=sorted({norm(x) for x in range(1,E.Q)})
    count=Counter(norm(E.mul(E.inv(a),x)) for a in P0 for x in pair)
    assert set(count)==set(P0) and set(count.values())=={3}
    return dict(base_q=q,degree=d,defining_polynomial=f,trace_one_population=len(H),projective_directions=len(P0),triangle=pair,incidence=3)
print(json.dumps(dict(status='PASS',fixtures=[
    one(2,[1,1,0,1],2),one(2,[1,1,0,0,1],2),one(2,[1,0,1,0,0,1],2),
    one(3,[1,2,0,1],3),one(5,[1,1,0,1],5),one(2,[1,1,0,0,0,0,1],4)
]),indent=2))
