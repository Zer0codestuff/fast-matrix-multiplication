from itertools import product
from pathlib import Path
import json

def add(a,b,p):
    z=a.copy()
    for i,x in b.items():
        w=(z.get(i,0)+x)%p
        if w:z[i]=w
        else:z.pop(i,None)
    return z
def mul(a,b,p):
    z={}
    for i,x in a.items():
        for j,y in b.items():
            w=(z.get(i+j,0)+x*y)%p
            if w:z[i+j]=w
            else:z.pop(i+j,None)
    return z
def sc(a,c,p):return {j:x*c%p for j,x in a.items() if x*c%p}
def power(a,n,p):
    out={0:1}
    for _ in range(n):out=mul(out,a,p)
    return out

nfixtures=0; monomials=0;slope_clusters=0
for q in (2,3,5,7,11):
    for k in (q+1,q*(q-1),q*q+1,q*q+q-1,4*q*q+3,4*q**4+17):
        s=(k+q-1)//q;e=(k+q-2)//(q-1)
        if e<=s:continue
        eps={(q-1)*e:1}
        c={q*s:1,(q-1)*e+s:q-1}
        pts=[]
        for a,b in product(range(q),repeat=2):
            u={s:1}
            if a:u[e]=a
            v=sc(u,b,q)
            assert power(u,q,q)==add(mul(eps,u,q),c,q)
            assert power(v,q,q)==mul(power(u,q-1,q),v,q)
            for i,j in product(range(q),repeat=2):
                U=power(u,i,q)
                pointwise=mul(U,power(v,j,q),q)
                assert pointwise==sc(power(u,i+j,q),pow(b,j,q),q)
                monomials+=1
            pts.append((u,v,b))
        for u,v,b in pts:
            for U,V,B in pts:
                if (u,v)==(U,V):continue
                delta=min(min(add(u,sc(U,-1,q),q),default=100000000),min(add(v,sc(V,-1,q),q),default=100000000))
                assert delta>=(e if b==B else s)
                slope_clusters+=1
        nfixtures+=1
arith=0
for q in range(3,401):
    for k in range(1,10*q*q+1,q+3):
        s=(k+q-1)//q;e=(k+q-2)//(q-1);delta=(q-1)*e-k;l=(k+s+q-1)//q
        if e-s>=(q-1)*(q-2):
            assert k>=(q-1)*s+delta and (q-1)*l>=(q-2)*e+s
            arith+=1
# Exact thresholds at the elementary sufficient boundary, also for q-large.
for q in range(3,1000):
    for w in (-3,-1,0,1,7):
        k=q*(q-1)**2*(q-2)+w
        s=(k+q-1)//q;e=(k+q-2)//(q-1);delta=(q-1)*e-k;l=(k+s+q-1)//q
        if e-s>=(q-1)*(q-2):
            assert k>=(q-1)*s+delta and (q-1)*l>=(q-2)*e+s
            arith+=1
r=dict(status='PASS',prime_interpolation_fixtures=nfixtures,exact_monomial_evaluations=monomials,exact_slope_pair_valuations=slope_clusters,guard_checks=arith)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
