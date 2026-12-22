#!/usr/bin/env python3
"""Replay optimal projected border tape: evaluation and ordered coefficient tests."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

class Field:
    def __init__(self,p):
        self.p=p
        if p==2:
            self.order=128
            def mul(a,b):
                z=0
                while b:
                    if b&1:z^=a
                    a<<=1
                    if a&128:a^=0b10000011
                    b>>=1
                return z
            self._mul=[[mul(a,b) for b in range(128)] for a in range(128)]
            self.mul=lambda a,b:self._mul[a][b]
            self.add=lambda a,b:a^b
            self.neg=lambda a:a
        else:
            self.order=p
            self.mul=lambda a,b:(a*b)%p
            self.add=lambda a,b:(a+b)%p
            self.neg=lambda a:(-a)%p
        self.t=next(a for a in range(2,self.order)
                     if len({self.pw(a,i) for i in range(self.order-1)})==self.order-1)
    def pw(self,a,n):
        if n<0:
            assert a
            n%=self.order-1
        z=1
        while n:
            if n&1:z=self.mul(z,a)
            a=self.mul(a,a)
            n>>=1
        return z
    def poly_mul(self,a,b):
        z=[0]*(len(a)+len(b)-1)
        for i,j in product(range(len(a)),range(len(b))):
            z[i+j]=self.add(z[i+j],self.mul(a[i],b[j]))
        return z
    def esum(self,seq):
        z=0
        for a in seq:z=self.add(z,a)
        return z

def run(p,k,w):
    f=Field(p); q=k+w-1; L=(k-1)**2+2*(k-1)*(w-1)+1
    assert q<f.order
    nodes=[f.pw(f.t,L+h) for h in range(q)]
    assert len(set(nodes))==q
    poly=[1]
    for v in nodes:poly=f.poly_mul(poly,[f.neg(v),1])
    assert len(poly)==q+1 and poly[-1]==1
    ll=[]
    for h,v in enumerate(nodes):
        numerator=[1]; den=1
        for j,other in enumerate(nodes):
            if j==h:continue
            numerator=f.poly_mul(numerator,[f.neg(other),1])
            den=f.mul(den,f.add(v,f.neg(other)))
        assert den
        ll.append([f.mul(x,f.pw(den,-1)) for x in numerator])
    powers=[[f.pw(v,g) for v in nodes] for g in range(k+2*w-2)]
    rem=[]
    touched=0
    for g,ev in enumerate(powers):
        if g<q:
            predicted=[int(g==a) for a in range(q)]
        else:
            predicted=[f.neg(f.esum(f.mul(poly[d],rem[g-q+d][a]) for d in range(q)))
                       for a in range(q)]
            touched+=1
        got=[f.esum(f.mul(ev[j],ll[j][a]) for j in range(q)) for a in range(q)]
        assert got==predicted
        rem.append(got)
    built={}
    routes=Counter()
    for i,l,j,m in product(range(k),range(w),repeat=2):
        g=i+l+w-1-m
        a_shift=-i*i-2*i*l; b_shift=2*j*m
        for a in range(k):
            d=a+w-1
            lhs=f.mul(f.pw(f.t,a_shift+b_shift+a*a),rem[g][d])
            # Independent pointwise multiplication of the two encoded factors.
            rhs=f.mul(f.pw(f.t,a*a),f.esum(f.mul(ll[h][d],
                f.mul(f.mul(f.pw(f.t,a_shift),f.pw(nodes[h],i+l)),
                      f.mul(f.pw(f.t,b_shift),f.pw(nodes[h],w-1-m))))
                                       for h in range(q)))
            assert lhs==rhs
            if i!=j:
                routes['literal_cross_addresses_checked']+=1
                continue
            if g>=q:
                assert a_shift+b_shift+a*a+L>0
                routes['wrapped_diagonal_coefficients_checked']+=1
            elif g==d:
                exp=a_shift+b_shift+a*a
                assert exp==(a-i)**2
                assert (exp==0)==(a==i and l==m)
                if exp==0:
                    assert lhs==1
                    routes['surviving_diagonal_coefficients']+=1
                else:routes['positive_unwrapped_coefficients_checked']+=1
            else:
                assert lhs==0
                routes['structural_zero_diagonal_coefficients_checked']+=1
    assert routes['surviving_diagonal_coefficients']==k*w
    return dict(p=p,k=k,w=w,paid_gate_arity=q,node_field=f.order,
                highest_excess_power_count=touched,**routes)

sizes=[(1,1),(3,1),(1,5),(2,3),(3,2),(4,7),(8,4),(9,9),(16,3),(5,12)]
results=[run(p,k,w) for p in (2,17,257) for k,w in sizes if k+w-1<(128 if p==2 else p)]
sums=dict(Counter({x:sum(z.get(x,0) for z in results) for x in
       ('surviving_diagonal_coefficients','literal_cross_addresses_checked',
        'wrapped_diagonal_coefficients_checked','positive_unwrapped_coefficients_checked',
        'structural_zero_diagonal_coefficients_checked')}))
out=dict(fixtures=results,**sums)
Path(__file__).with_name('MULTILANE-PRIVATE-BORDER-ALL-WIDTHS-OPTIMUM-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

