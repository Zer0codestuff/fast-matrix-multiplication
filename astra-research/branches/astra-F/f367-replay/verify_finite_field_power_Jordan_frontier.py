from itertools import product
from pathlib import Path
import json

def E(q,n):
    out=0
    while n:n//=q;out+=n
    return out

def poly_mul(a,b,p):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            z=(c.get(i+j,0)+x*y)%p
            if z:c[i+j]=z
            else:c.pop(i+j,None)
    return c

def mpmul(a,b,p):
    c={}
    for (i,u),x in a.items():
        for (j,v),y in b.items():
            key=(i+j,u+v); z=(c.get(key,0)+x*y)%p
            if z:c[key]=z
            else:c.pop(key,None)
    return c

def comps(n,p):
    if p==1:
        yield (n,);return
    for a in range(n+1):
        for S in comps(n-a,p-1):yield (a,)+S

def validate_gaps(p,d):
    assert d>=p and not d%p
    bank=[[{0:1}] for _ in range(p)]
    for a in range(p):
        for n in range(d):bank[a].append(poly_mul(bank[a][-1],{1:1,**({0:(-a)%p} if a else {})},p))
    count=0;limit=d-d//p;high=0
    for hist in comps(d,p):
        if hist[0]<1 or hist[0]==d:continue
        f={0:1}
        for a,N in enumerate(hist):
            f=poly_mul(f,bank[a][N],p)
        gap=d-max(i for i in f if i<d)
        assert gap<=limit
        high=max(high,gap);count+=1
    assert high==limit
    return count

def fixtures(p,r,k):
    d=p**r;cap=d-d//p;e=(k+cap-1)//cap
    pts=list(product(range(p),repeat=r))
    f={(0,0):1}
    for node in pts:
        g={(1,0):1}
        for j,a in enumerate(node):
            if a:g[(0,e+j)]=(-a)%p
        f=mpmul(f,g,p)
    assert f[d,0]==1
    assert all(x in [p**j for j in range(r+1)] and (x==d or y>=k) for (x,y) in f)
    for drop in (False,True):
        nodes=pts[1:] if drop else pts
        n=len(nodes)
        assert all(gap>=k or xx==d for xx,gap in f)
        # Interpolation inverse denominators on the full or zero-deleted set.
        counts=[sum(e+next(j for j,(a,b) in enumerate(zip(u,v)) if a!=b)
                    for v in nodes if u!=v) for u in nodes]
        assert max(counts)==(n-1)*e+E(p,n-1)
    return len(f)

finite=0;coeffs=0;cases=0
for p,rs in ((2,range(1,7)),(3,range(1,4)),(5,range(1,3)),(7,range(1,2))):
    for r in rs:
        d=p**r
        finite+=validate_gaps(p,d)
        for k in (1,2,3,d//2,d-1,d,d+1,3*d+5):
            coeffs+=fixtures(p,r,k)
            cases+=2
ans=dict(status='PASS',split_root_histograms=finite,transport_cases=cases,subspace_exact_coefficients=coeffs)
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(ans))
