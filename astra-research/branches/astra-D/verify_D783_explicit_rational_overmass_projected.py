#!/usr/bin/env python3
"""Verify the stored invariant mixture exactly, without invoking any LP."""
from pathlib import Path
src=Path('audit_D782_small_exact_amplitude_dual_obstruction.py').read_text()
setup,sep,_=src.partition('\nS=[s.Rational(i,2)')
assert sep
exec(setup)
cert=json.loads(Path('audit-D782-small-exact-amplitude-dual-obstruction.json').read_text())['exact_certificate']
witness=json.loads(Path('audit-D783-explicit-rational-overmass-projected.json').read_text())
def atom(desc):
 if desc[0]=='base':
  a,b=T[desc[1]]
  return s.Matrix(a)/4,s.Matrix(b)/4
 if desc[0]=='tan':
  _,i0,v,q,i,j,side=desc
  a,b=T[i0]; a=s.Matrix(a)/4; b=s.Matrix(b)/4
  eps=s.Rational(v,q)
  R=s.eye(4);R[i,i]=R[j,j]=(1-eps*eps)/(1+eps*eps);R[i,j]=2*eps/(1+eps*eps);R[j,i]=-R[i,j]
  return (a*R,b) if not side else (a,b*R)
 assert desc[0]=='cert'
 e,d=cert[desc[1]]['parity']
 a,b,c,u=[[s.Rational(x) for x in z] for z in cert[desc[1]]['quaternions']]
 return make(a,b,e),make(c,u,d)
want=s.Matrix([s.Rational(sum(r[j] for r in rows),64*256) for j in range(15)])
out=s.zeros(15,1);tot=s.Integer(0);ref=s.Integer(0)
for node in witness['choices']:
    A,B=atom(node['atom']);p=s.Rational(node['weight'])
    assert A.T*A==s.eye(4) and B.T*B==s.eye(4) and p>0
    out+=p*s.Matrix(evalQ(A,B,(A*B).T));tot+=p
    if node['atom']==['base',0]:ref+=p
assert out==want and tot==1 and ref>s.Rational(1,64)+s.Rational(1,10000)
print(json.dumps({'proved':True,'exact_conditions':15,'selected_orbits':len(witness['choices']),'identity_mass':str(ref),'identity_mass_lower':str(s.Rational(1,64)+s.Rational(1,10000))}))
