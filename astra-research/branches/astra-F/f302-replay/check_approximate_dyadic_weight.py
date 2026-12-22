from fractions import Fraction as F
from random import Random
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f290-replay'))
from check_weighted_substitution import vp,prod,add,rank

def path(k):
    d=2**k-1
    a,b=[1],[0,1]
    for _ in range(2,d+1):
        a,b=b,[-(a[j] if j<len(a) else 0)+(b[j-1] if j else 0) for j in range(len(b)+1)]
    assert len(b)==d+1 and b[-1]==1
    vals=[(vp(z,2),F(d-j,2**(k-1))) for j,z in enumerate(b[:-1]) if z]
    assert all(v>=bound for v,bound in vals)
    return len(vals)

def fixture(p,h,B,a,c,M,rng):
    N=2**h
    H=[x for x in range(N) if a<=x.bit_count()<=c]
    choose=lambda :rng.sample(H,min(3,len(H)))
    s1={x:choose() for x in range(N) if x.bit_count()<a}
    s2={x:choose() for x in range(N) if x.bit_count()<a}
    def lift(x,s):
        return {x:F(1)}|{z:F((-1)**((x+z)%2),p**B) for z in s[x]}
    def pert(u,v):
        out={}
        for i,x in u.items():
            for j,y in v.items():
                k=(37*i+19*j+7)%N
                t=(i+2*j+1)%p
                out[k]=out.get(k,0)+p**M*t*x*y
        return {i:x for i,x in out.items() if x}
    assert all(vp(z,p)>=M for u,v in [(0,0),(1,3),(5,7)] for z in pert({u:1},{v:1}).values())
    assert all(vp(z,p)>0 for y in H[:9] for z in pert(lift(0,s1),{y:1}).values())
    q=a-2*B-1
    cap=min(h,2*q,2*(M-2*B)-1)
    D=[z for z in range(N) if z.bit_count()<=cap]
    A=[]
    ccount=0
    for z in D:
        L=0
        for i in range(h):
            if (z>>i)&1 and L.bit_count()<q:L|=1<<i
        u,v=lift(L,s1),lift(z^L,s2)
        delta=pert(u,v)
        assert all(vp(x,p)>=M-2*B>F(z.bit_count(),2) for x in delta.values())
        w=add(prod(u,v,p),delta)
        err=add(w,{z:-1})
        assert all(vp(x,p)+F(i.bit_count(),2)>F(z.bit_count(),2) for i,x in err.items())
        ccount+=len(delta)
        A.append([F(p)**(i.bit_count()//2-z.bit_count()//2)*w.get(i,0) for i in D])
    assert rank(A,p)==len(D)
    return {'p':p,'h':h,'B':B,'M':M,'output_minor':len(D),'perturbed_entries':ccount}

def main():
    rng=Random(302)
    print(json.dumps(dict(status='PASS',
                          literal_dyadic_coefficient_counts={k:path(k) for k in range(2,10)},
                          weighted_graph_products=[fixture(p,8,1,5,6,5,rng) for p in (2,3,7)]),
                     indent=2))
if __name__=='__main__':main()
