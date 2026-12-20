"""Finite exact dyadic budgets underlying the stopped-walk model."""
from functools import lru_cache
from fractions import Fraction as Q
import hashlib, json
from intervals import I, add, sub, mul, inv, log_bounds, pow_bounds

@lru_cache(None)
def symmetric(K,L):
    assert 0<=K<=L
    b=min(K,L//3)
    stop=7**b * 2**(K+L-3*b)
    if K<3:return stop
    return min(stop,14*(solve(K-3,L-2)+solve(K-2,L-3)))

def solve(K,L):return symmetric(min(K,L),max(K,L))

l2=log_bounds(2)
D=sub(I(3),mul(log_bounds(7),inv(l2)))
alpha=sub(I(1),mul(I(Q(1,5)),D))
rows=[]
for N in (24,48,96,192,384,768):
    # The unselected dimension can be any >=max(K,L). Factor it out.
    K=L=N
    exact=solve(K,L)
    harmonic=pow_bounds(2,mul(I(K+L),alpha))
    # Report the exact normalized charge as an outward interval.
    ratio=mul(I(exact),inv(harmonic)) if harmonic[1] < 2**200 else (
        Q(exact,harmonic[1]),Q(exact,harmonic[0]))
    assert 0<ratio[0]<=ratio[1]<=1
    rows.append({"selectable_sides":[f"2^{K}",f"2^{L}"],"exact_paid_Q":str(exact),
                 "factor_out":"unselected side",
                 "ratio_to_harmonic_display":[float(ratio[0]),float(ratio[1])]})
# Cross-check the recurrence after restoring the omitted side exponent
# against an independent three-axis direct dynamic program.
@lru_cache(None)
def classical_B(k,l,m,i):
    dims=[k,l,m]
    t=min([dims[i]//3]+[dims[j] for j in range(3) if j!=i])
    return 28**t*2**(k+l+m-5*t)

@lru_cache(None)
def original(k,l,m):
    r=min(2**(k+l+m),classical_B(k,l,m,0),classical_B(k,l,m,1))
    if min(k,l)>=3 and m>=1:
        r=min(r,28*(original(k-3,l-2,m-1)+original(k-2,l-3,m-1)))
    return r
verified=[]
for K,L in [(0,0),(2,6),(8,8),(12,17),(24,24),(41,43),(48,48),(12,36),(30,70)]:
    M=max(K,L)+3
    x=original(K,L,M)
    assert x==2**M*solve(K,L)
    verified.append({"integer_log_sides":[K,L,M],"budget":str(x)})
print(json.dumps({"balanced_paid_budgets":rows,"independent_three_axis_cases":verified,
    "symmetric_states":symmetric.cache_info().currsize},sort_keys=True))
