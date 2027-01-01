"""Finite exact arithmetic controls for the quantitative widening/scale logic."""
from fractions import Fraction as Q
import json
counts={}
def check(ok,key):
 assert ok,key
 counts[key]=counts.get(key,0)+1
# Replace pi by arbitrary enclosing rational interval values; every inequality
# here holds uniformly on [3,22/7]. No floating point trigonometry.
for pi in [Q(i,j) for j in range(1,13) for i in range(3*j, 22*j//7+1)]:
 for e in [Q(n,d) for d in range(20,101) for n in range(1,min(6,d//10)+1)]:
  a=Q(5,2)-e; tau=1-e; p=a+tau/2;m=a-tau/2;b=pi/2+e/10
  check(p==3-3*e/2 and m==2-e/2,"exact_endpoint_exponents")
  check(pi/2-tau*b>=e,"quantitative_widened_ratio_margin")
  check(pi<p*b<3*pi/2 and pi/2<m*b<pi,"widened_endpoint_sign_ranges")
# Algebraic passage from exact growth deficit to reciprocal threshold.
for a in [Q(2)+Q(n,1000) for n in range(501)]:
 d=Q(5,2)-a
 check(1/a-Q(2,5)==d/(Q(5,2)*a),"reciprocal_deficit_literal")
 check(Q(4,25)*d<=1/a-Q(2,5)<=Q(1,5)*d,"reciprocal_deficit_constant_guards")
# Inverse margin and QC ratio elementary scalar inequalities.
for q in range(1,301):
 for l in [Q(1,10),Q(1,2),Q(1),Q(2),Q(10),Q(q),1/Q(q)]:
  r=l
  check((r+1)**2 <= 4*max(r,1)**2,"qc_ratio_denominator_bound")
  check(4*r/(r+1)**2>=min(r,1/r),"qc_ratio_exp_guard")
# Exact window separations and series exponents: large local window sits
# inside the tail-comparison window and a later fundamental interval.
for L in range(4,513):
 check(Q(7*L,8)-Q(3*L,4)==Q(L,8),"primitive_tail_window_margin")
 for n in [0,L//8,L//4,L//2]:
  s=Q(-L,2)
  if n<=L/4:
   check(s-n>=-Q(3*L,4),"comparison_window_inclusion")
print(json.dumps({"scope":"exact scalar arithmetic only; quantitative inverse/product proof in RATE.md","counts":counts,"total":sum(counts.values())},sort_keys=True,indent=2))
