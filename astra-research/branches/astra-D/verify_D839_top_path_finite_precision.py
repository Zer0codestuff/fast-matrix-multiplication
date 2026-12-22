#!/usr/bin/env python3
"""Exact mantissa budget and leaf midpoint for the D832 maximal path."""
from verify_D827_DPS48_finite_precision_fourth_moment import trace, Q, Path, json
from verify_D823_DPS48_stochastic_rounding_variance import load,sms
from itertools import product
from math import lcm

def main():
 out=[];max_extra=0
 for tag,k in [('L',4),('R',2)]:
  txt=Path(f'D818-public-accurate48-{tag}.slp').read_text();G,O=trace(txt,16,48)
  assert [list(p)for p,_ in O]==sms(Path(f'd801-dps-public-4x4x4-accurate_{tag}.sms'))
  caps=[]
  for i,(g,_)in enumerate(G):
   den=lcm(*(x.denominator for x in g));assert den.bit_count()==1
   # At any fixed intra-block index all nonzero inputs are + or minus the common scale,
   # with no more than k block positions (A0 support 4, B0 support 2).
   m=sum(sorted((abs(int(x*den))for x in g),reverse=True)[:k])
   caps.append((m.bit_length(),m,den,i))
  L,m,D,idx=max(caps); max_extra=max(max_extra,L+(tag=='R'))
  out.append(dict(stage=tag,additions=len(G),support_cap=k,max_numerator=m,bit_length=L,some_tight_gate=idx,its_denominator=D))
 # The D832 histogram uses the same pinned physical P (integer scaled by 4).
 T=load();W=sms(Path('d801-dps-public-4x4x4-accurate_P.sms'));assert max(abs(int(4*x))for r in W for x in r)==4
 assert set(abs(int(4*x))for r in W for x in r)=={0,1,4}
 D=json.loads(Path('verify-D832-eighth-moment-branching.json').read_text())
 assert D['top_multiplicity_per_orientation']==1 and D['max_scaled_multiplier']==128 and D['top_mass']=='1/3456'
 # A0 integer coefficients have |U(A0)|<=8. After scaling V by 4, |4V(B0)|<=8.
 assert max(sum(sorted(map(abs,U),reverse=True)[:4])for U,V,c in T)<=8
 assert max(sum(sorted((abs(4*x)for x in V),reverse=True)[:2])for U,V,c in T)<=8
 F=[(a,b,c)for a,b,c in product(range(1,9),range(1,9),(1,4)) if a*b*c==128]
 assert F==[(4,8,4),(8,4,4)]
 assert max_extra<=6
 cert=dict(per_stage=out,top_scaled_factor_patterns=F,leaf_magnitude_ratio_per_level=8,
           precision_extra_bits_sufficient=max_extra,top_mass=D['top_mass'],fixed_entry_eighth_moment_exponential_base='32/27')
 Path('verify-D839-top-path-finite-precision.json').write_text(json.dumps(cert,indent=2)+'\n');print(json.dumps(cert),flush=True)
if __name__=='__main__':main()
