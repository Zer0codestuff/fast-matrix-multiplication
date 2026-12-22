#!/usr/bin/env python3
"""Exclude every algebraic root of the conservative regular pairspan gcds."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,numpy as np
from flint import fmpz_poly
from verify_D873_DPS48_full_tangent import mod
def main():
 P=Path('verify-D922-DPS48-missing-profile-arc.json')
 J=Path('verify-D924-DPS48-third-character-special-points.json')
 Z=json.loads(P.read_bytes());T=json.loads(J.read_bytes())
 p=1009
 def ev(P,a):
  R=0
  for x in reversed(P):
   q=Q(x);R=(R*a+q.numerator*pow(q.denominator,-1,p))%p
  return R
 results=[]
 for X in T['paired_spans']:
  i,j=X['axes'];f=fmpz_poly(X['remaining']);assert f
  for g,n in f.factor()[1]:
   assert g.degree()==2 and g[0]==-1 and g[2]==1 and g[1] in (-1,-4)
   roots=[a for a in range(p)if int(g(a))%p==0];assert len(roots)==2
   for a in roots:
    H=np.zeros((48,3,16),np.int64)
    for Q0 in Z['factors']:
     k,b=Q0['slot'],Q0['axis'];d=ev(Q0['den'],a);assert d
     for l,c in enumerate(Q0['num']):H[k,b,l]=ev(c,a)*pow(d,-1,p)%p
    A=np.einsum('ti,tj->tij',H[:,i],H[:,j]).reshape(48,256)
    E,r=mod(A%p,p).rref();assert r==48
    use=[next(j for j in range(256)if E[k,j])for k in range(48)]
    results.append(dict(axes=X['axes'],exceptional_irreducible_over_Q=[int(v)for v in g.coeffs()],
      good_prime=p,residue_root=a,exact_modular_rank_lower=r,basis_rows=use))
 doc=dict(source_pin=hashlib.sha256(P.read_bytes()).hexdigest(),selected_minors_pin=hashlib.sha256(J.read_bytes()).hexdigest(),
   all_regular_complex_parameter_pairspans_rank=48,checks=results,
   reason='A modular unit evaluation at one root of each monic irreducible Q exception rules out polynomial divisibility by that quadratic after clearing denominators.')
 S=json.dumps(doc,indent=2)+'\n';Path('replay-D925-DPS48-third-character-pairspan-exceptions.json').write_text(S)
 print(hashlib.sha256(S.encode()).hexdigest(),len(results),flush=True)
if __name__=='__main__':main()
