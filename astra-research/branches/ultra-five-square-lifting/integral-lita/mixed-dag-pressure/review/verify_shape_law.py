"""Exact rational interval and finite dyadic checks for the entropy shape law."""
from fractions import Fraction as Q
import json
from intervals import I, add, sub, mul, inv, log_bounds, logi, pow_bounds

ln2 = log_bounds(2)
D = sub(I(3), mul(log_bounds(7), inv(ln2)))
alpha = sub(I(1), mul(I(Q(1,5)), D))

def f(p):
    terms = add(pow_bounds(2,p),pow_bounds(2,mul(I(-1),p)))
    return mul(logi(mul(I(Q(1,2)),terms)), inv(mul(I(5),ln2)))

def equation(p):
    return add(add(p,mul(I(2),f(p))),mul(I(Q(1,10)),D))

lo, hi = Q(-1,20), Q(-1,1000)
assert equation(I(lo))[1] < 0 < equation(I(hi))[0]
for _ in range(90):
    m = (lo+hi)/2
    fl, fh = equation(I(m))
    if fh < 0: lo = m
    elif fl > 0: hi = m
    else: raise ArithmeticError("root interval lacks strict sign")
p = lo,hi
q = f(p)
a,b = pow_bounds(2,mul(I(-1),p)),pow_bounds(2,p)
r = mul(sub(a,b),inv(mul(I(5),add(a,b))))
gap = sub(mul(I(Q(1,5)),D),mul(I(4),q))
p_contact = add(q,mul(I(Q(1,2)),p))
contact = mul(I(Q(-1,20)),D)
assert p_contact[0]<=contact[1] and contact[0]<=p_contact[1]
assert p[1]<0<q[0] and Q(1,1000)<r[0]<r[1]<Q(1,100)
assert gap[0]>Q(38,1000)
v=Q(201,400) # (1+5/1000)/2; interior entropy point
H2=mul(I(-1),mul(add(mul(I(v),log_bounds(v)),mul(I(1-v),log_bounds(1-v))),inv(ln2)))
entropy_psi=mul(I(Q(1,5)),sub(H2,I(1)))
assert entropy_psi[1]<0
mid=add(I(5),mul(I(8),alpha))
end=sub(mid,gap)
def rows(vals):
    return {k: {"fraction":list(map(str,v)), "display":list(map(float,v))}
            for k,v in vals.items()}
print(json.dumps(rows({"D":D,"alpha":alpha,"p_star":p,"q":q,"r_star":r,
    "nonconvex_gap":gap,"midpoint":mid,"endpoints":end,
    "entropy_value_at_r_1_1000":entropy_psi}), sort_keys=True))
