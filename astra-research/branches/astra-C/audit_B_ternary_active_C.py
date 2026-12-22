"""Independent geometric exhaustive check for the 3-symbol systematic active grid."""
from collections import Counter
from itertools import product
from fractions import Fraction

def audit(S,ell,L,cols):
    def bits(x,n): return [(x>>i)&1 for i in range(n)]
    G=list(product(*([range(4)]*ell+[range(1<<L)])))
    active=list(product(*([S]*ell+[range(1<<L)])))
    domain=set(active)
    idx={a:i for i,a in enumerate(active)}
    N=len(active);k=1<<ell
    assert N==3**ell*2**L
    h=lambda z: sum(0 for _ in ()) # overwrite with linear XOR sum below
    def h(z):
        u=0
        for c,b in zip(cols,bits(z,ell)):
            if b:u^=c
        return u
    def H(t,z):
        return tuple(v if b else 0 for v,b in zip(t[:ell],bits(z,ell)))+(t[-1]&h(z),)
    def XOR(a,b):return tuple(x^y for x,y in zip(a,b))
    # Exact constrained pair counts, independent of the chosen matchings.
    for z in range(k):
        n=sum(all(x[j]==y[j] for j,b in enumerate(bits(z,ell)) if b) and
              not ((x[-1]^y[-1])&h(z)) for x,y in product(active,repeat=2))
        assert Fraction(n,N*N)==Fraction(1,3**z.bit_count()*2**h(z).bit_count())
    visited=bytearray(N*N);bank=set();bad=0;ngood=0
    for t in G:
        active_t=[a for a in active if XOR(a,t) in domain]
        stag={H(t,z) for z in range(k)}
        if len(stag)<k:
            bad+=len(active_t)
            groups=[[a] for a in active_t]
        else:
            assert all(XOR(a,z) in domain and XOR(XOR(a,z),t) in domain
                       for a,z in product(active_t,stag))
            groups=[];seen=set()
            for a in active_t:
                if a in seen:continue
                g=[XOR(a,H(t,z)) for z in range(k)]
                assert not seen.intersection(g)
                seen.update(g);groups.append(g);ngood+=1
            assert len(seen)==len(active_t)
        for g in groups:
            c=[XOR(x,t) for x in g]
            for i,(x,y) in enumerate(zip(g,c)):
                assert x in domain and y in domain
                key=N*idx[x]+idx[y]
                assert not visited[key];visited[key]=1
                for j,u in enumerate(c):
                    if i==j:continue
                    z=i^j
                    assert all(x[a]==u[a] for a,b in enumerate(bits(z,ell)) if b)
                    assert not ((x[-1]^u[-1])&h(z))
                    bank.add((x,u,z))
    upper=sum(Fraction(N*N,3**z.bit_count()*2**h(z).bit_count()) for z in range(1,k))
    assert sum(visited)==N*N and bad+ngood*k==N*N
    assert bad<=upper and len(bank)<=upper
    print(f"S={S}, ell={ell}, L={L}: {N*N} outputs exactly once, bad {bad}, good groups {ngood}, cross tuples {len(bank)}, incidence upper {upper}")

for S in ((0,1,3),(1,2,3)):
    audit(S,2,3,(3,6))
    audit(S,3,2,(1,2,3))
