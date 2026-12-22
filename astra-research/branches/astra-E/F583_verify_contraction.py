from fractions import Fraction as Q
import contextlib,io,json
from itertools import product
from random import Random
with contextlib.redirect_stdout(io.StringIO()):
    from F582_verify_hybrid_policy_improvement import value,stop

rng=Random(583)
alpha_bar=Q(2,3)
cases=0
total_steps=0
for trial in range(256):
    menus=[(stop,*[(max(Q(2),Q(rng.randrange(2,7),2)),Q(rng.randrange(0,8),4),
                    rng.choice((Q(1,2),Q(1,3),Q(2,3))),rng.randrange(3))
                   for j in range(2)]) for i in range(3)]
    def T(v):
        return tuple(min(r[0] if r[1] is None else max(r[0],r[1]+r[2]*v[r[3]]) for r in menus[i]) for i in range(3))
    policy_vals=[value(pi) for pi in product(*menus)]
    truth=tuple(min(x[i] for x in policy_vals) for i in range(3))
    assert T(truth)==truth
    lower=(Q(2),)*3;upper=(Q(3),)*3
    for j in range(1,31):
        ll,uu=T(lower),T(upper)
        assert all(a<=b<=p<=c<=d for a,b,p,c,d in zip(lower,ll,truth,uu,upper))
        assert max(c-b for b,c in zip(ll,uu))<=alpha_bar**j
        lower,upper=ll,uu
        total_steps+=1
    cases+=1

# Fixture affine exponents in basis (1,w), w=log_2(7), so no logarithms are needed.
pA=(Q(1),Q(2,3));pB=(Q(2),Q(1,3))
add=lambda u,v:tuple(a+b for a,b in zip(u,v))
mul=lambda c,v:tuple(c*a for a in v)
assert pA==add((Q(0),Q(1,2)),mul(Q(1,2),pB))
assert pB==add((Q(3,2),Q(0)),mul(Q(1,2),pA))
print(json.dumps({'menus_checked':cases,'exhaustive_policy_comparisons':cases*27,
                  'rational_bracket_iterations':total_steps,'uniform_rational_factor':'2/3',
                  'physical_feedback_fixture_log_price_basis_exact':[[str(x) for x in pA],
                                                                       [str(x) for x in pB]]},indent=2))
