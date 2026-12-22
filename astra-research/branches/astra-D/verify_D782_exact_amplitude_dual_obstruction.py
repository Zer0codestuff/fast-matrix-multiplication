#!/usr/bin/env python3
"""Verify saved 4-atom exact certificate; do not run either sampled LP."""
from pathlib import Path
src=Path('audit_D782_small_exact_amplitude_dual_obstruction.py').read_text()
definitions,sep,_=src.partition('\nS=[s.Rational(i,2)')
assert sep
exec(definitions)
witness=json.loads(Path('audit-D782-small-exact-amplitude-dual-obstruction.json').read_text())
assert len(witness['exact_certificate'])==4 and len(rows)==64 and len(deriv)==756
assert rr.rank()==12
total=s.zeros(1,15)
for item in witness['exact_certificate']:
    e,d=item['parity']
    u,v,w,z=([s.Rational(a) for a in b] for b in item['quaternions'])
    assert all(sum(a*a for a in b)==1 for b in (u,v,w,z))
    A,B=make(u,v,e),make(w,z,d)
    assert A.T*A==s.eye(4) and B.T*B==s.eye(4)
    t=s.Rational(item['positive_multiplier'])
    assert t>0
    total+=t*s.Matrix([evalQ(A,B,(A*B).T)])
# Rather than trusting the original nullspace basis or LP, exhibit membership
# of the weighted evaluation row in the span of necessary exact equalities.
# The solve on a row basis is small; use explicit pivot rows.
ids=rr.T.rref()[1]
small=rr[list(ids),:]
m,free=small.T.gauss_jordan_solve(total.T)
assert len(free)==0 and (m.T*rhs[list(ids),:])[0]==-s.Rational(1,256)
print(json.dumps({'exact':True,'valid_unit_pairs':4,'value_constraints':64,'gradient_constraints':756,'rank':len(ids),'forced_evaluation':'-1'}))
