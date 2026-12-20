"""Outward rational critical-window renewal certificate."""
from fractions import Fraction as Q
import json
from intervals import I, add, sub, mul, inv, log_bounds, logi, pow_bounds

# Solve u^6 (1+u^2)^4 = 14 by integer/rational comparisons.
lo,hi=Q(9,10),Q(1)
def F(u):return u**6*(1+u*u)**4-14
assert F(lo)<0<F(hi)
for _ in range(120):
    m=(lo+hi)/2
    if F(m)<0:lo=m
    else:hi=m
u=(lo,hi)
ln2=log_bounds(2)
D=sub(I(3),mul(log_bounds(7),inv(ln2)))
cosh=mul(I(Q(1,2)),add(u,inv(u)))
q=mul(logi(cosh),inv(mul(I(5),ln2)))
lam=add(mul(I(Q(3,10)),D),q)
u2=mul(u,u)
P3=inv(add(I(1),u2))
P7=sub(I(1),P3)
margin=sub(mul(I(64),sub(mul(I(Q(1,30)),D),q)),mul(I(6),lam))
assert margin[0]>0
Z=lambda d: pow_bounds(2,sub(mul(I(d),lam),mul(I(min(d//3,0)),D)))
v={d:Z(d) for d in range(7)}
witness=[]
for d in range(-1,-65,-1):
    go=add(mul(P3,v[d+3]),mul(P7,v[d+7]))
    stop=Z(d)
    if stop[1]<go[0]:witness.append(d)
    v[d]=(min(stop[0],go[0]),min(stop[1],go[1]))

def sm(run):
    result=I(0)
    for x in run:result=add(result,x)
    return result
J=mul(add(mul(P3,sm(v[d] for d in range(-64,-61))),
          mul(P7,sm(v[d] for d in range(-64,-57)))),
      inv(add(mul(I(3),P3),mul(I(7),P7))))
assert 1<J[0]<=J[1]<Q(3,2)
assert J[1]-J[0]<Q(1,10**24)
Jshort=mul(add(mul(P3,sm(Z(d) for d in range(-3,0))),
               mul(P7,sm(Z(d) for d in range(-3,4)))),
           inv(add(mul(I(3),P3),mul(I(7),P7))))
assert max(J[0],Jshort[0]) <= min(J[1],Jshort[1])
mid=mul(I(Q(1,2)),J)
vals={"u":u,"P3":P3,"P7":P7,"stop_cutoff_slack":margin,
      "J_minus":J,"J_minus_short":Jshort,"critical_a_zero":mid}
print(json.dumps({"strict_stops_before_zero":witness,
  "bounds":{k:{"fraction":list(map(str,v)), "display":list(map(float,v))}
            for k,v in vals.items()}},sort_keys=True))
