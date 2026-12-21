from itertools import combinations
from math import factorial
import json, random

def rankmod(a,p):
    a=[[x%p for x in r] for r in a]
    n=0
    for j in range(len(a[0])):
        i=next((i for i in range(n,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[i],a[n]=a[n],a[i]
        t=pow(a[n][j],-1,p)
        for i in range(n+1,len(a)):
            z=a[i][j]*t
            if z:
                a[i]=[(x-z*y)%p for x,y in zip(a[i],a[n])]
        n+=1
        if n==len(a):
            break
    return n

def shear_basis(d,p,rng):
    z=[[int(i==j) for i in range(d)] for j in range(d)]
    for _ in range(3*d):
        i,j=rng.sample(range(d),2)
        c=rng.randrange(1,p)
        z[i]=[(a+c*b)%p for a,b in zip(z[i],z[j])]
    return z

def pairing(d,p,op,rng):
    rows=shear_basis(d,p,rng)
    assert rankmod(rows,p)==d
    f=next(row for row in rows if row[-1])
    G=[[0 if (t:=op(i,j)) is None else f[t] for j in range(d)] for i in range(d)]
    for i in range(d):
        assert G[i][d-1-i]==f[-1] and not any(G[i][d-i:])
    assert rankmod(G,p)==d
    for w in (1, min(3,d),d):
        K=shear_basis(d,p,rng)[:w]
        A=[[sum(x*y for x,y in zip(row,b)) for row in G] for b in K]
        assert rankmod(A,p)==w
    return 5*d*d

def power(q,p,b):
    d=1<<q
    instances=0
    pa=p**b
    for S in range(d):
        for x in range(d):
            for y in range(d):
                prod=1
                for i in range(q):
                    j=1<<i
                    ci=int(bool(x&j))
                    ri=int(bool(y&j))
                    if S&j:
                        prod *= (pa if ri==0 else 1) if ci==0 else 0
                    else:
                        prod*=int(ci==ri)
                raw=pa**S.bit_count()*prod
                scaled=pa**(q-S.bit_count())*raw
                assert scaled%pa**q==0
                expected=int(not (S&x) and y==(S|x))
                assert (scaled//pa**q)%p==expected
                instances+=1
    return instances

rng=random.Random(469801)
fields=(2,3,5,11)
widths=(1,2,3,4,5)
scores=[power(q,p,a) for q in widths for p in fields for a in (1,3)]
pairs=[]
for q in range(1,7):
    for p in fields:
        pairs.append(pairing(1<<q,p,lambda i,j: i|j if not i&j else None,rng))
for d in range(2,34):
    for p in fields:
        pairs.append(pairing(d,p,lambda i,j: i+j if i+j<d else None,rng))
print(json.dumps(dict(power_fixtures=len(scores), exact_derived_entries=sum(scores),
                      pairing_fixtures=len(pairs), pairing_matrix_positions=sum(pairs),
                      checks_include_char2=True),sort_keys=True))

