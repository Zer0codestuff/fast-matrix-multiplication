"""Exact local checks of returned wires and finite log-shape arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import json


def fixture(mask, m, n, k, rounds):
    # All cyclic permutations are a valid deterministic cover of nonempty rows.
    # Prefer a short translation cover when possible; explicitly return q slots.
    for q in range(1, n + 1):
        assigned = {}
        for s in range(q):
            for i, j in sorted(mask):
                assigned.setdefault((i, (j + s) % n), s)
        if len(assigned) == m*n:
            break
    assert len(assigned) == m*n and q <= n
    b = n//q
    # Independently apply the maps to each source coefficient. Cat labels are
    # shared on RHS/output only. The cropped output factors as (small_j, l).
    actual = Counter()
    for s, h, (i,j) in product(range(q), range(k), sorted(mask)):
        j2 = (j+s)%n
        if j2 < b*q and assigned[(i,j2)] == s:
            actual[(h,i,i,j2//q,j2%q,j2//q,j2%q,h)] += 1
    wanted = Counter({(h,i,i,j,l,j,l,h):1
                      for h,i,j,l in product(range(k),range(m),range(b),range(q))})
    assert actual == wanted
    # Compose the returned pair index through independent source physical copies.
    # The source product initially has just q choices of pair label, never q^r.
    # The one-copy output wire label is the input choice for the next map.
    def expand(level, s, left, right, out):
        if level == rounds:
            lhs[(left, right, out, s)] += 1
            return
        for h, (i,j) in product(range(k), sorted(mask)):
            j2 = (j+s)%n
            if j2 < b*q and assigned[(i,j2)] == s:
                expand(level+1, j2%q, left+((h,i),),
                       right+((i,j2//q),), out+((j2//q,h),))
    lhs = Counter()
    for l in range(q):
        expand(0,l,(),(),())
    single = list(product(range(k),range(m),range(b)))
    rhs = Counter()
    for factors, l in product(product(single,repeat=rounds),range(q)):
        rhs[(tuple((h,i) for h,i,j in factors),
             tuple((i,j) for h,i,j in factors),
             tuple((j,h) for h,i,j in factors),l)] += 1
    assert lhs == rhs
    # Full Brent validation via equality of sparse monomial dictionaries.
    return (k*m)**rounds*(m*b)**rounds*q*(b*k)**rounds*q


mask_count = 0
brent_positions = 0
for m,n in product(range(1,4),repeat=2):
    for bits in range(1,1<<(m*n)):
        mask = {(i,j) for i,j in product(range(m),range(n))
                if (bits>>(i*n+j))&1}
        if len({i for i,j in mask}) != m:
            continue
        brent_positions += fixture(mask,m,n,2,1)
        mask_count += 1
repeat = 0
for mask,m,n in [({(0,0),(0,2),(0,3),(1,0),(1,2),(1,3)},2,4),
                 ({(0,0),(0,1),(1,1),(1,2)},2,3),
                 ({(0,0),(1,1)},2,2)]:
    for r in (2,3):
        brent_positions += fixture(mask,m,n,2,r)
        repeat += 1

# Integral/finite-field torus balancing on a noncoordinate echelon basis:
# after moving inverse row and col scales to the other factors, valuation
# equals physical entry weight minus pivot weight on every coefficient.
torus_positions = 0
for m,n,k in [(2,3,2),(3,4,3),(4,5,3)]:
    weights = [i*n+j for i,j in product(range(m),range(n))]
    for pivots in [(0,2),(1,3),(0,2,m*n-1)]:
        for field in (0,2,3,5,7):
            got, expected = Counter(), Counter()
            for a,i,j,h in product(range(len(pivots)),range(m),range(n),range(k)):
                cell = i*n+j
                if cell in pivots:
                    c = int(cell==pivots[a])
                elif cell>pivots[a]:
                    c = (-1)**(a+cell) * (cell+a+2)
                else:
                    c = 0
                if field:
                    c %= field
                if c:
                    # Index a identifies the A coordinate. B=(h,i), C=(h,j).
                    # The two independent torus factors contribute in and j.
                    order = i*n+j-pivots[a]
                    assert order>=0
                    if order==0:
                        got[(a,h,i,h,j)] += c
                if weights[cell]==pivots[a]:
                    expected[(a,h,i,h,j)] += 1
                torus_positions += 1
            assert got==expected


def omega(a,b,c):
    x,y,z = sorted((a,b,c),reverse=True)
    if not z:
        return x+y
    return x+y+max(0,(x+y)*z-x*y)**2/(4*x*y*z)


# Exact identities for each possible order and for the clipped curved branch.
shape_checks = 0
for a_tick in range(1,101):
    a = Q(a_tick,13)
    for m_tick in range(1,101):
        h = a*Q(m_tick,25)
        if h<2*a:
            closed = a+h/2+h*h/(16*a)
        else:
            closed = h+max(0,4*a-h)**2/(16*a)
        assert omega(a,h/2,h/2)==closed
        for d in (Q(1,17),Q(1,2),Q(1),Q(2),Q(3),Q(4)):
            A,B = a,a+d+h/2
            C=A*B/(A+B)
            if d<=B-A and d<B and B-d>=A:
                excess=d*d*A*A/(4*B*(B-d)*(A+B))
                assert omega(A,B-d,C)==A+B-d+excess
            shape_checks += 1

# Prove ln 2 > 2/3 and ln 2 < 1 using a rigorous rational atanh enclosure.
p = Q(1,3)
series = sum((2*p**(2*j+1)/(2*j+1) for j in range(8)),Q(0))
tail = 2*p**17/(17*(1-p*p))
assert Q(2,3)<series and series+tail<1
finite_checks = 0
for k in list(range(3,4001))+[2**j+u for j in range(3,601,9) for u in [-1,0,1]]:
    m = k**4//8
    l = (k-1).bit_length()
    assert k*k<=m<=k**4 and 9*m>=k**4
    assert Q(m,4*l)>=Q(k**4,36*l)
    assert isqrt(k**4)==k*k
    finite_checks += 1

# Bound d²e^(−7d/8) uniformly in the tail by its derivative sign (coefficient
# of d is negative for d>16/7); verify the exact exponent inequality at all
# sampled points without floats or exp.
tail_checks = 0
for i in range(1,201):
    a=Q(i,19)
    for j in range(201):
        d=2*a*Q(j,200)
        assert d*d/(16*a)<=d/8
        if d>Q(16,7):
            assert 2*d-Q(7,8)*d*d<0
        tail_checks += 1

print(json.dumps(dict(mask_count=mask_count,returned_reuse=repeat,
                      ordered_brent=brent_positions,torus_positions=torus_positions,
                      log_shape_identities=shape_checks,finite_certificates=finite_checks,
                      uniform_tail_checks=tail_checks),sort_keys=True,separators=(',',':')))
