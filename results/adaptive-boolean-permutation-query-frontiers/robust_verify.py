from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations,product
from math import comb,isqrt
import random,json
c=defaultdict(int)
# Literal distributions on selected subsets give exact per-edge inclusion p
# even when each vertex's random count is rounded to an integer.
for d in range(1,10):
    for den in range(1,13):
        for num in range(den+1):
            p=F(num,den); mu=p*d; f=mu.numerator//mu.denominator
            frac=mu-f
            dist={}
            for size,prob in ((f,1-frac),(f+1,frac)):
                if not prob:continue
                for s in combinations(range(d),size):
                    dist[s]=prob/comb(d,size)
            assert sum(dist.values())==1
            assert sum(len(s)*pr for s,pr in dist.items())==mu
            assert sum((len(s)-mu)**2*pr for s,pr in dist.items())<=mu
            for j in range(d):
                assert sum(pr for s,pr in dist.items() if j in s)==p
                c['individual_exact_inclusion']+=1
            c['rounded_count_distributions']+=1

# Test graph orientation, identical marginal, capacity and normalized
# error expectation. Rational substitute using ceil sqrt r only makes
# the per-row cap stricter; check the corresponding constant bounds.
rng=random.Random(921826)
for _ in range(4000):
    m=rng.randrange(1,35); l=rng.randrange(1,35);h=rng.randrange(1,40)
    g={(i,j) for i in range(m) for j in range(l) if rng.random()<.42}
    r=len(g)
    if not r:continue
    dr=[sum(i==a for a,b in g) for i in range(m)]
    dc=[sum(j==b for a,b in g) for j in range(l)]
    a=defaultdict(list);b=defaultdict(list)
    for i,j in g:
        if dr[i]**2<=4*r:a[i].append((i,j))
        elif dc[j]**2<=4*r:b[j].append((i,j))
    chosen=max((a,b),key=lambda d:sum(map(len,d.values())))
    r0=sum(map(len,chosen.values()));assert 8*r0>=3*r
    sq=isqrt(r);sq+=(sq*sq<r)
    p=min(F(1),F(h,2*sq));mu=p*r0
    assert all(p*len(z)<=h for z in chosen.values())
    if h*h>=r:assert 32*mu>=3*r
    else:assert (32*mu)**2>=9*h*h*r
    delta=F(rng.randrange(101),10000)
    bad=set(rng.sample(sorted(g),int(delta*r)))
    expected_bad=p*sum(e in bad for z in chosen.values() for e in z)
    assert expected_bad<=F(8,3)*delta*mu
    c['graph_uniform_thinning']+=1

# Independent removal of all bad edges, and keep at least half the total.
# Exact probability of retaining enough good edges conditional on removal.
for e in range(4,91):
    for eta in (F(1,8),F(1,16),F(1,32),F(1,64)):
        for bad in range(int(eta*e)+1):
            good=e-bad
            threshold=(e+1)//2
            keep=sum(F(comb(good,j))*(1-eta)**j*eta**(good-j)
                     for j in range(threshold,good+1))
            assert keep>=F(1,2)
            assert eta**bad*keep>=eta**bad/2
            c['all_bad_removed_and_keep']+=1

# Exact normalized Walsh projection trace on every Hamming ball for small N.
for N in range(1,9):
    points=list(range(1<<N))
    for q in range(N+1):
        frequencies=[a for a in points if a.bit_count()<=q]
        Dq=sum(comb(N,j) for j in range(q+1))
        assert len(frequencies)==Dq
        for rad in range(N+1):
            B=sum(comb(N,j) for j in range(rad+1))
            y=(N*13+q*7+rad)%len(points)
            hamming=[x for x in points if (x^y).bit_count()<=rad]
            assert len(hamming)==B
            trace=F(sum(sum(((-1)**((a&x).bit_count()))**2 for a in frequencies)
                        for x in hamming),len(points))
            assert trace==F(B*Dq,1<<N)
            c['fourier_hamming_trace']+=1
    # characters orthogonal on all points
    for a in points:
        assert sum((-1)**((a&x).bit_count()) for x in points)==(len(points) if a==0 else 0)
        c['walsh_orthogonality']+=1
print(json.dumps(dict(sorted(c.items())),sort_keys=True,indent=2))
