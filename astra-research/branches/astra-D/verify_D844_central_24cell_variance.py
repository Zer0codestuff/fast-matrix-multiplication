#!/usr/bin/env python3
"""Exact fourth-moment certificate for three dyadic central bases and improved rates."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
from math import ceil
from verify_D827_DPS48_finite_precision_fourth_moment import root_cap

def main():
 I=[[Q(i==j)for j in range(4)]for i in range(4)]
 H=[[Q((-1)**((i&j).bit_count()),2)for j in range(4)]for i in range(4)]
 K=[[-r[0]]+r[1:]for r in H]
 bases=[I,H,K];V=[r for B in bases for r in B]
 for B in bases:
  assert all(sum(a*b for a,b in zip(r,s))==int(i==j)for i,r in enumerate(B)for j,s in enumerate(B))
 assert len({tuple(s*x for x in r)for s in (-1,1)for r in V})==24
 for a,b,c,d in product(range(4),repeat=4):
  x=sum(r[a]*r[b]*r[c]*r[d]for r in V)/12
  assert x==Q((a==b and c==d)+(a==c and b==d)+(a==d and b==c),24)
 old=json.loads(Path('verify-D843-separable-variance-propagation.json').read_text())[0]
 F=[]
 for row in old['exact_class_coefficients']:
  a,b,c,d=map(Q,row);assert a-c-b-d>=0 and b+d>=0
  F.append((a+c+b+d)/2)
 assert F==list(map(Q,('359/3456','67/384','67/384','45/128')))
 w=[9,3,3,1];s1=sum(t*z for t,z in zip(w,F));s2=sum(t*z*z for t,z in zip(w,F))
 assert s1==Q(7,3) and max(F)==Q(45,128) and s2<Q(1427,3072)
 out=dict(orthonormal_bases=list([list(map(str,r))for r in B] for B in bases),exact_fourth_tensor_checks=256,
          exact_new_class_f=list(map(str,F)),Frobenius_variance_factor=str(s1),fixed_entry_variance_factor=str(max(F)),variance_profile_2_factor_squared=str(s2),
          expected_added_scalar_block_adds_per_macro=str(Q(2,3)*8*8),products_per_macro=48)
 table=[]
 P=json.loads(Path('verify-D843-separable-variance-propagation.json').read_text());H={Q(z['u']):z for z in json.loads(Path('verify-D842-DPS48-signed-covariance-forcing.json').read_text())}
 for o in P:
  u=Q(o['u'])
  if not u:continue
  f=[]
  for z in o['exact_class_coefficients']:
   a,b,c,d=map(Q,z);assert a-c-b-d>=0 and b+d>=0
   f.append((a+b+c+d)/2)
  s0=sum(q*a for q,a in zip(w,f));s1=max(f);sp=root_cap(sum(q*a*a for q,a in zip(w,f)))
  F=H[u];h0=max(map(Q,F['frobenius_exact_eigenvalues']))+max(map(Q,F['frobenius_perturbation_eigenvalues']))
  hh=[max(map(Q,e))+max(map(Q,p))for e,p in zip(F['fixed_exact_eigenvalues'],F['fixed_perturbation_eigenvalues'])]
  hp=Q(F['hp_exact']);c0=root_cap(1+h0/(u*u*(s0-1)));c1=root_cap(max(Q(1),max(h/(u*u*(1-z))for h,z in zip(hh,f))));cp=root_cap(max(Q(1),hp/(u*u*(1-sp))))
  rr=lambda x: Q(ceil(10*x),10)
  base=Q(ceil(1000*float(s0)**.25),1000);assert base**4>=s0
  table.append(dict(u=str(u),Frobenius_f=str(s0),fixed_f=str(s1),
                    Frobenius_prefactor=str(rr(c0)),fixed_entry_prefactor=str(rr(c1)),variance_profile_sqrt_prefactor=str(rr(cp)),
                    Frobenius_base_per_binary_level=str(base)))
 out['finite_rounding_other_stages_with_exact_extra_basis']=table
 Path('verify-D844-central-24cell-variance.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='orthonormal_bases'})
if __name__=='__main__':main()
