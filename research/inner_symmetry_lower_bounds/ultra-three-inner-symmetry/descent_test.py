#!/usr/bin/env python3
"""Separable trace-pair descent including trace(1)=0; dense-basis exact finite fields."""
from itertools import product
import json
def test(p,f,M):
    d=len(f)-1;one=(1,)+(0,)*(d-1);zero=(0,)*d;x=(0,1)+(0,)*(d-2)
    def mul(a,b):
        c=[0]*(2*d-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):c[i+j]+=u*v
        for k in range(2*d-2,d-1,-1):
            t=c[k];c[k]=0
            for i in range(d):c[k-d+i]-=t*f[i]
        return tuple(v%p for v in c[:d])
    def power(a,h):
        u=one
        while h:
            if h&1:u=mul(u,a)
            a=mul(a,a);h//=2
        return u
    roots=[power(x,j) for j in range(M)]
    assert len(set(roots))==M and power(x,M)==one
    # Degree of primitive-M-root extension over Fp by its Frobenius orbit:
    u=x;F=[]
    while u not in F:F.append(u);u=power(u,p)
    assert u==x and len(F)==d
    # Independently certify every nonzero residue has a multiplicative inverse.
    assert all(power(a,p**d-1)==one for a in product(range(p),repeat=d) if a!=zero)
    def tr(a):
        u=a;out=[0]*d
        for _ in range(d):
            out=[(i+j)%p for i,j in zip(out,u)];u=power(u,p)
        assert u==a and not any(out[1:]);return out[0]
    basis=[power(x,i) for i in range(d)]
    theta=next((tuple(j*c%p for c in b) for b in basis for j in range(1,p) if j*tr(b)%p==1),None)
    assert theta and tr(theta)==1 and tr(one)==0
    for i,a in enumerate(basis):
        for j,b in enumerate(basis):
            vals=[tr(mul(mul(theta,roots[k]),a))*tr(mul(roots[-k],b))%p for k in range(M)]
            z=mul(mul(theta,a),b)
            assert sum(vals)%p==M*tr(z)%p
            h=1;a2=mul(a,roots[h]);b2=mul(b,roots[-h])
            vals2=[tr(mul(mul(theta,roots[k]),a2))*tr(mul(roots[-k],b2))%p for k in range(M)]
            assert vals2==vals[h:]+vals[:h]
    return dict(base_prime=p,degree=d,root_order=M,trace_one=tr(one),theta=theta,theta_trace=tr(theta),basis_pairs=d*d,cyclic_permutation_checks=d*d)
if __name__=='__main__':
    print(json.dumps([test(2,(1,1,1),3),test(2,(1,0,0,1,0,0,1),9),test(3,(1,1,1,1,1,1,1),7)],indent=2))
