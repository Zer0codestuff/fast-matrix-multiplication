#!/usr/bin/env python3
"""Standalone integer coefficient and dyadic sanity checks for F573."""
from fractions import Fraction
from itertools import product
import json

# row-major 11,12,21,22 in A,B,C (ordinary outputs, not trace covectors transposed)
STRASSEN = [
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
 ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
 ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
]
UNIT = [tuple(int(i==j) for i in range(4)) for j in range(4)]
CLASSICAL = [(UNIT[2*i+k],UNIT[2*k+j],UNIT[2*i+j])
             for i,k,j in product(range(2),repeat=3)]
COUNT_CHECKS = 0

def check_tensor(terms):
    global COUNT_CHECKS
    for a,b,c in product(range(4),repeat=3):
        i,k=divmod(a,2); l,j=divmod(b,2)
        assert sum(u[a]*v[b]*w[c] for u,v,w in terms)==int(l==k and c==2*i+j)
        COUNT_CHECKS+=1

def apply(sequence,costs):
    return sum(costs[s] for s in sequence)

def dp(orders,depth,down_cost):
    rows=[(1,1,1)]
    for d in range(1,depth+1):
        previous=dict(zip('ABO',rows[-1]))
        rows.append(tuple(min([8**d]+[apply(t,previous) for t in orders[s]])
                          for s in 'AB')+(down_cost**d,))
    return rows

def seq(t):
    return tuple(t)

for f in (STRASSEN,CLASSICAL):
    check_tensor(f)

# Any slot naming valid: coefficient identities do not refer to phase labels.
base=seq('AAAAAAB')
Atrap=seq('AAAAAAA')
fatal=seq('ABBBBBO')
tie=seq('ABBBBBBO')
closed=seq('ABBBBBBB')
for row,t in ((base,STRASSEN),(Atrap,STRASSEN),(fatal,STRASSEN),(tie,CLASSICAL),
              (closed,CLASSICAL)):
    assert len(row)==len(t)
    check_tensor([factor for _,factor in zip(row,t)])

n=24
cases={
 'fatal':dp({'A':[base],'B':[fatal]},n,8),
 'tie':dp({'A':[base],'B':[tie]},n,7),
 'trap':dp({'A':[base,Atrap],'B':[fatal]},n,8),
 'closed':dp({'A':[base],'B':[closed]},n,8),
}
for d in range(n+1):
    a,b,_=cases['fatal'][d]
    if d>=2:
        assert 8**(d-2)<=a<=8**d
    if d>=1:
        assert 8**(d-1)<=b<=8**d
    a,b,_=cases['tie'][d]
    assert 7**d<=min(a,b)<=max(a,b)<=(d+1)*7**d
    a,b,_=cases['trap'][d]
    assert a==7**d
    if d>=1:
        assert 8**(d-1)<=b<=8**d

# (13+sqrt(5))/2 is between 7 and 8: charpoly (p-6)(p-7)-1.
p=lambda x:(x-6)*(x-7)-1
assert p(7)<0<p(8)
# (11+sqrt(5))/2 is between 6 and 7: wrong root if downstream costs omitted.
q=lambda x:(x-6)*(x-5)-1
assert q(6)<0<q(7)
# p-root bounds in Q small enough for a useful exact dyadic DP check.
L=Fraction(7618,1000); U=Fraction(7619,1000)
assert p(L)<0<p(U)
for d,(a,b,_) in enumerate(cases['closed']):
    assert Fraction(1,2)*L**d<=min(a,b)<=max(a,b)<=2*U**d

print(json.dumps({
  'Brent_coefficients_checked_with_repeated_label_checks':COUNT_CHECKS,
  'depth_checked_exact_integer':n,
  'A_B_and_downstream_costs_at_last_depth':{k:v[-1] for k,v in cases.items()},
  'analytic_results':{
    'fatal_exit':'both 3; dropping exit would give log2((11+sqrt(5))/2)',
    'tie':'both log2(7); positive paid outgoing floor ties',
    'phase_trap':'A log2(7), B 3; union SCC is not enough',
    'closed':'both log2((13+sqrt(5))/2); every one-phase fixed-depth pure-return macro is cubic',
  },
},indent=2))
