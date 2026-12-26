from fractions import Fraction as F
import json

# Q[x]/Phi_(2p), p odd prime. Phi_(2p)=1-x+x^2-...+x^(p-1).
counts=dict(nodes=0,analytic=0,mixed=0,margin=0,padding=0)
for p in (3,5,7,11,13):
    d=p-1;q=d//2
    zero=(F(0),)*d
    one=(F(1),)+zero[1:]
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    def sc(a,b):return tuple(a*x for x in b)
    def mon(k):
        k%=2*p;s=1
        if k>=p:k-=p;s=-1
        if k<d:return tuple(F(s if i==k else 0) for i in range(d))
        return tuple(F(-s*(-1)**i) for i in range(d))
    def mul(a,b):
        c=zero
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:c=add(c,sc(x*y,mon(i+j)))
        return c
    def asum(terms):
        a=zero
        for x in terms:a=add(a,x)
        return a
    z=[mon(2*j+1) for j in range(p)]
    for j in range(p):
        assert z[j]!=one
        assert mon((2*j+1)*p)==sc(-1,one)
        assert mul(z[j],mon(-(2*j+1)))==one
        assert mon(-(2*j+1))==z[p-1-j]
        counts['nodes']+=4
    assert z[(p-1)//2]==sc(-1,one);counts['padding']+=1
    for r in (F(3,4),F(7,8),F(63,64)):
        aa=[sc(F(1,p),add(one,asum(sc(r**a,add(mon((2*j+1)*a),mon(-(2*j+1)*a))) for a in range(1,q+1)))) for j in range(p)]
        for b in range(q+1):
            assert asum(mul(aa[j],mon((2*j+1)*b)) for j in range(p))==sc(r**b,one)
            counts['analytic']+=1
        assert asum(mul(a,a) for a in aa)==sc((1+2*sum(r**(2*a) for a in range(1,q+1)))/p,one)
        counts['analytic']+=1
        # The exact mixed Gram comparison factors into the two analytic sums.
        # Evaluate every cross term literally (including pair/diagonal allocation).
        for a in range(q+1):
            left=[mul(aa[j],mon(-(2*j+1)*a)) for j in range(p)]
            for b in range(q+1):
                right=[mul(aa[j],mon((2*j+1)*b)) for j in range(p)]
                diag=asum(mul(left[j],right[j]) for j in range(p))
                pairs=asum(add(mul(left[j],right[l]),mul(left[l],right[j])) for j in range(p) for l in range(j+1,p))
                assert add(diag,pairs)==sc(r**(a+b),one)
                counts['mixed']+=1
        for j in range(p):
            x=add(z[j],sc(-r,one));xstar=add(mon(-(2*j+1)),sc(-r,one))
            excess=add(mul(x,xstar),sc(-(1-r)**2,one))
            expected=sc(r,add(sc(2,one),sc(-1,add(z[j],mon(-(2*j+1))))))
            assert excess==expected and excess!=zero
            # At the chosen complex embedding expected>=0 because |z|=1.
            counts['margin']+=1
print(json.dumps(counts,sort_keys=True))
