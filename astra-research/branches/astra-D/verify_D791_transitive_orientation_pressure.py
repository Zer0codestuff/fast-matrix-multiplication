#!/usr/bin/env python3
"""Exact seed, exact random-tree DP examples, induction constants for the probabilistic theorem."""
from pathlib import Path
src=Path('verify_D789_switched_frobenius_pressure.py').read_text().split('F0=base')[0]
exec(src)
from math import lcm, isqrt
from random import Random

B=base(F(127,121),F(61,68))
zz=[]
for a,b,c in B:
    w=sum(x*x for x in flat(a))*sum(x*x for x in flat(b))
    up=bounds_sqrt(w,10**13)[1]
    zz.append([up*abs(u) for u in flat(c)])
mu=sum(sum(a) for a in zz)/4
assert mu<F('4.470367')
vmax=max(max(x) for x in zz)
assert vmax<mu
sums=[sum(zz[t][j] for t in range(7))/mu for j in range(4)]
assert max(sums)-min(sums)<1
row_sq=[sum((zz[t][j]/mu)**2 for t in range(7)) for j in range(4)]
assert max(row_sq)<F(1,2)
den=lcm(*(x.denominator for rr in zz for x in rr))
ints=[[int(x*den) for x in rr] for rr in zz]
assert all(x==F(y,den) for rr,ss in zip(zz,ints) for x,y in zip(rr,ss))
rng=Random(791)

# By recurrence a DP entry at remaining depth L is an int over den**L.
def dp(L,rng):
    if not L:return [1]
    s=rng.randrange(4)
    src=[dp(L-1,rng) for _ in range(7)]
    out=[]
    for j in range(4):
        bs=[ints[t][j^s] for t in range(7)]
        out.extend(sum(x*y for x,y in zip(bs,rr)) for rr in zip(*src))
    return out

depth_records=[]
for L,count in [(1,10),(2,10),(3,10),(4,6),(5,5),(6,2)]:
    worst=F(0)
    for x in range(count):
        A=dp(L,rng)
        assert len(A)==4**L
        actual=[F(z,den**L) for z in A]
        assert sum(actual)/len(actual)==mu**L
        norm=max(actual)/mu**L
        worst=max(worst,norm)
        res=1+2*(isqrt(L)+1) # = 1+2ceil(sqrt(L+1)) for integers L>=0
        assert norm<res
    depth_records.append(dict(level=L,checked_trees=count,largest_normalized_weight=float(worst),bound=res))

# Recheck one independently randomized two-level physical exact formula.
s0=rng.randrange(4); children=[rng.randrange(4) for _ in range(7)]
bank=[]
for t,outer in enumerate(B):
    for inner in B:
        bank.append(tuple(kron(a,b) for a,b in zip(state(outer,s0),state(inner,children[t]))))
brent(bank,4)
yield_out=dict(rational_seed=['127/121','61/68'],padded_weight_mean=str(mu),mean_approx=float(mu),
               atom_weight_max_upper=str(vmax),atom_max_approximately=float(vmax),
               row_square_normalized_upper=str(max(row_sq)),row_square_approximately=float(max(row_sq)),
               row_sums_normalized_range_approximately=float(max(sums)-min(sums)),
               certifies_Hoeffding_C='1/4',trees=depth_records,
               full_depth2_Brent_equations=4096,
               exact_rational_weight_upper_table=[[str(x) for x in z] for z in zz],
               sampled_root_state=s0,sampled_immediate_subtrees=children)
Path('verify-D791-transitive-orientation-pressure.json').write_text(json.dumps(yield_out,indent=2)+'\n')
print(json.dumps(yield_out))
