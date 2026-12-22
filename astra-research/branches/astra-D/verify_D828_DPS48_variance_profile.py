#!/usr/bin/env python3
"""Exact sufficient coefficients for the whole matrix's l2 variance profile."""
from verify_D825_DPS48_random_signed_orientation_variance import Q, Path, json, vvmap, run
from verify_D827_DPS48_finite_precision_fourth_moment import root_cap

def main():
 T=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP'];D=[(16,48),(16,48),(48,16)]; L=[]
 for u in [Q(0),Q(1,1024),Q(1,256),Q(1,64),Q(1,16)]:
  A,B,C=[vvmap(x,n,r,u)[0]for x,(n,r)in zip(T,D)]; fs,hs=run(A,B,C,u)
  f,h=[[max(ee[i:i+4])for i in range(0,16,4)] for ee in (fs[1],hs[1])]
  if not u:assert f==[Q(5,36),Q(5,24),Q(5,24),Q(1,2)]
  # At a pair of simplex vertices exactly 9, 3, 3, 1 output blocks have the four classes.
  w=[9,3,3,1]
  f2,h2=[sum(k*v*v for k,v in zip(w,r0))for r0 in (f,h)]
  fa,ha=root_cap(f2),root_cap(h2)
  assert fa<1 and min(f+h)>=0
  P=dict(u=str(u),four_class_variance_amplifications=list(map(str,f)),four_class_variance_forcing=list(map(str,h)),
         whole_variance_profile_amplification_squared=str(f2),whole_variance_profile_forcing_squared=str(h2),
         amplification_upper=str(fa),forcing_upper=str(ha))
  if u:
   K=max(Q(1),ha/((1-fa)*u*u));c=1+int(root_cap(K));assert c*c>K
   P['variance_profile_sqrt_bound_prefactor']=c
  L.append(P)
  print({k:v if k.startswith('variance_profile') or k=='u' else float(Q(v))for k,v in P.items()if k in ('u','amplification_upper','forcing_upper','variance_profile_sqrt_bound_prefactor')},flush=True)
 Path('verify-D828-DPS48-variance-profile.json').write_text(json.dumps(L,indent=2)+'\n')
if __name__=='__main__':main()
