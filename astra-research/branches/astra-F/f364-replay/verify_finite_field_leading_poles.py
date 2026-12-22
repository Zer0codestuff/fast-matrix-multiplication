from itertools import product, permutations
from pathlib import Path
import json

def E(q,n):
    out=n
    while n:
        n//=q; out+=n
    return out

def valdiff(q,i,j):
    assert i!=j
    val=1
    while i%q==j%q:
        i//=q; j//=q; val+=1
    return val

collisions=0
for q in range(2,18):
    for n in range(1,80):
        a=[sum(valdiff(q,i,j) for j in range(n) if i!=j) for i in range(n)]
        assert max(a)==E(q,n-1)
        for i in range(n,min(q**5,n+50)):
            s=sum(valdiff(q,i,j) for j in range(n))
            assert s>=E(q,n)
            if i==n: assert s==E(q,n)
            collisions+=1

def add(a,b,p):
    return [(x+y)%p for x,y in zip(a+[0]*max(0,len(b)-len(a)),b+[0]*max(0,len(a)-len(b)))]
def mul(a,b,p):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]=(out[i+j]+x*y)%p
    return out
def digits(p,i):
    a=[0]
    while i: a.append(i%p); i//=p
    return a
def valuation(a):
    return next((i for i,x in enumerate(a) if x),None)
def negative(a,p):
    return [(-x)%p for x in a]

def monom_lowers(n,d):
    return {i for i in product(range(d+1),repeat=n) if sum(i)<=d}

polys=0; denoms=0
for p in (2,3,5,7,11):
    for n,d in ((1,17),(2,6),(3,4),(4,3)):
        for f in range(2):
            L=monom_lowers(n,d) if f==0 else {i for i in product(range(d+1),repeat=n) if sum(ii*ii for ii in i)<=d*d}
            def cone(alpha,beta):return all(a<=b for a,b in zip(alpha,beta))
            border={tuple(a+(j==i) for j,a in enumerate(alpha)) for alpha in L for i in range(n)}-L
            border={beta for beta in border if all(not cone(gamma,beta) or gamma==beta for gamma in border)}
            globalK=max(sum(E(p,a) for a in alpha) for alpha in L)
            for alpha in border|L:
                for beta in L:
                    ans=[1]
                    for ai,bi in zip(alpha,beta):
                        for l in range(ai):
                            ans=mul(ans,add(digits(p,bi),negative(digits(p,l),p),p),p)
                    if cone(alpha,beta):
                        assert valuation(ans)==sum(valdiff(p,bi,l) for ai,bi in zip(alpha,beta) for l in range(ai))
                    else:
                        assert not any(ans)
                    polys+=1
            for alpha in L:
                for beta in L:
                    if not cone(beta,alpha):continue
                    ans=[1]
                    for ai,bi in zip(alpha,beta):
                        for l in range(ai+1):
                            if l!=bi: ans=mul(ans,add(digits(p,bi),negative(digits(p,l),p),p),p)
                    assert 0<=valuation(ans)<=sum(E(p,a) for a in alpha)<=globalK
                    denoms+=1

cwcoeffs=0
for q in range(1,19):
    D=q+2
    for a,b,c in product(range(D),repeat=3):
        I=(a,b,c)
        # char-2 literal standard CW formula: t^3 P(t), q+2 product terms.
        powers={}
        def addp(k):powers[k]=powers.get(k,0)^1
        for i in range(1,q+1):
            if all(j in (0,i) for j in I): addp(1+sum(j!=0 for j in I))
        if all(j!=q+1 for j in I): addp(2*sum(j!=0 for j in I))
        if all(j in (0,q+1) for j in I):
            d=3*sum(j!=0 for j in I);addp(d)
            if q%2:addp(d+1)
        assert not any(powers.get(i,0) for i in range(3))
        J=[j for j in I if j]
        expected=J==[q+1] or (len(J)==2 and J[0]==J[1]<=q)
        assert powers.get(3,0)==expected
        cwcoeffs+=1

d=dict(status="PASS",digit_prefix_collision_fixtures=collisions,newton_grid_valuations=polys,newton_denominator_polynomials=denoms,binary_CW_exact_coefficients=cwcoeffs)
Path(__file__).with_name("result.json").write_text(json.dumps(d,indent=2)+"\n")
print(json.dumps(d))
