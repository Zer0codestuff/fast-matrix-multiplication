"""Exact rational interpolation + prime palette + projective shortening replay."""
from fractions import Fraction as F
from random import Random
from math import lcm
import json


def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                v[i+j]+=x*y
    return v


def rem(a,f):
    a=list(a)
    for i in range(len(a)-1,len(f)-2,-1):
        if a[i]:
            for j,c in enumerate(f):
                a[i-len(f)+1+j]-=a[i]*c if j<len(f)-1 else a[i]
    return (a+[0]*(len(f)-1))[:len(f)-1]


def fold_top(k):
    # For α=-ζ-ζ⁻¹, C(α)=-ζ³-ζ⁻³; at primitive third roots α=1.
    p=[0,1]
    for _ in range(k-1):
        z=mul(mul(p,p),p)
        for i,x in enumerate(p):
            z[i]-=3*x
        p=z
    p[0]-=1
    return p


def primes(n):
    v=[True]*(n+1)
    v[0]=v[1]=False
    for p in range(2,n+1):
        if v[p]:
            yield p
            for i in range(p*p,n+1,p):
                v[i]=False


def order_real_3power(q,k):
    n=3**k
    d=1
    x=q % n
    while x not in (1,n-1):
        x=pow(x,3,n)
        d*=3
        assert d<=3**(k-1)
    return d


def toom(f, nodes):
    d=len(f)-1
    assert len(nodes)==2*d-2
    assert len(set(nodes))==len(nodes)
    rows=[]
    for a in nodes:
        g=[1]
        z=1
        for b in nodes:
            if a!=b:
                g=mul(g,[-b,1])
                z*=a-b
        rows.append([F(x,z) for x in rem(g,f)])
    high=rem([0]*(2*d-2)+[1],f)
    rows.append([high[j]-sum(a**(2*d-2)*v[j] for a,v in zip(nodes,rows))
                 for j in range(d)])
    for n in range(2*d-1):
        z=[sum(a**n*v[j] for a,v in zip(nodes,rows))+
           (rows[-1][j] if n==2*d-2 else 0) for j in range(d)]
        assert z==rem([0]*n+[1],f)
    return [lcm(*(F(x).denominator for x in v)) for v in rows]


def rank(matrix,q):
    M=[[x%q for x in v] for v in matrix]
    r=0
    for j in range(len(M[0])):
        k=next((k for k in range(r,len(M)) if M[k][j]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]
        z=pow(M[r][j],-1,q)
        M[r]=[z*x%q for x in M[r]]
        for k in range(r+1,len(M)):
            z=M[k][j]
            M[k]=[(x-z*y)%q for x,y in zip(M[k],M[r])]
        r+=1
    return r


def projective(q):
    return [(1,y) for y in range(q)]+[(0,1)]


def projective_check(rng, q, k):
    f=fold_top(k)
    e=len(f)-1
    assert order_real_3power(q,k)==e
    while True:
        x,y=[[rng.randrange(q) for _ in range(e)] for _ in range(2)]
        if rank([x,y],q)==2: break
    for u,v in projective(q):
        z=[(u*a+v*b)%q for a,b in zip(x,y)]
        M=[rem([0]*i+z,f) for i in range(e)]
        assert rank(M,q)==e
    for a in range(q):
        for b in range(q):
            assert sum((a*u+b*v)%q!=0 for u,v in projective(q))==(q if a or b else 0)


def residue_product_shortening(rng, q, e, c):
    g=e*c
    B=[[(int(i==j) if j>=i else rng.randrange(q)) for j in range(g)] for i in range(g)]
    bad=e-2
    deleted=set(rng.sample(range(g),bad))
    V=[v for i,v in enumerate(B) if i not in deleted]
    assert rank(V,q)==g-bad
    chosen=set()
    for i in range(c):
        Pi=[v[i*e:(i+1)*e] for v in V]
        assert rank(Pi,q)>=e-bad
        first=next(j for j,v in enumerate(Pi) if any(v))
        second=next(j for j,v in enumerate(Pi) if rank([Pi[first],v],q)==2)
        chosen.update([first,second])
    W=[V[j] for j in chosen]
    assert len(W)<=2*c and rank(W,q)==len(W)
    assert all(rank([v[i*e:(i+1)*e] for v in W],q)>=2 for i in range(c))
    # Count componentwise zero probabilities from the exact marginal ranks.
    total=q**len(W)
    ranks=[rank([v[i*e:(i+1)*e] for v in W],q) for i in range(c)]
    expected_numerator=e*sum(total-q**(len(W)-r) for r in ranks)
    assert expected_numerator*q*q >= g*(q*q-1)*total
    if len(W)<=5:
        from itertools import product
        observed=0
        for z in product(range(q),repeat=len(W)):
            v=[sum(x*w[j] for x,w in zip(z,W))%q for j in range(g)]
            observed+=e*sum(any(v[i*e:(i+1)*e]) for i in range(c))
        assert observed==expected_numerator
    return len(W)


def main():
    prime_count=0
    for k in range(2,9):
        e=3**(k-1)
        for q in primes(3*e):
            if q==3: continue
            assert (order_real_3power(q,k)==e)==(q%9 in [2,4,5,7])
            prime_count+=1
    tape_cases=[]
    for k in [2,3,4]:
        f=fold_top(k)
        e=len(f)-1
        for node_style in [0,1]:
            if node_style==0:
                nodes=list(range(2*e-2))
            else:
                nodes=[i if i%2 else -i for i in range(2*e-2)]
            d=toom(f,nodes)
            for q in primes(e-1):
                if q%9 not in [2,4,5,7]: continue
                count=sum(z%q==0 for z in d)
                assert count>=e-1
                tape_cases.append({'e':e,'q':q,'node_style':node_style,'bad_actual':count})
            assert max(d)>1
    rng=Random(280)
    plane_cases=0
    for q,k in [(2,2),(2,3),(5,3),(7,3),(11,4)]:
        for i in range(8):
            projective_check(rng,q,k)
            plane_cases+=1
    product_shapes=[residue_product_shortening(rng,q,e,c)
                    for q,e,c in [(2,9,2),(2,9,3),(5,27,2),(5,27,3),(7,27,3)]]
    print(json.dumps({'status':'PASS','residue_order_checks':prime_count,
                      'field_product_shortening_dimensions':product_shapes,
                      'field_plane_checks':plane_cases,'literal_tape_cases':tape_cases},indent=2))


if __name__=='__main__':
    main()
