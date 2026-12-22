#!/usr/bin/env python3
"""Sharp separable Gram variance propagation (as opposed to ambient pair spectral bounds)."""
from verify_D825_DPS48_random_signed_orientation_variance import Q, Path, json, np, product, vvmap, run
from verify_D827_DPS48_finite_precision_fourth_moment import root_cap

def params(L):
 a=(L[0]+3*L[1])/4;b=(L[0]-L[1])/4;c=(L[2]+L[3])/2;d=(L[2]-L[3])/2
 assert a>=0 and c>=0
 assert a-c-b-d>=0 and b+d>=0
 return a,b,c,d

def main():
 txt=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP'];D=[(16,48),(16,48),(48,16)];data=[]
 prev=json.loads(Path('verify-D842-DPS48-signed-covariance-forcing.json').read_text());prev={Q(o['u']):o for o in prev}
 for u in [Q(0),Q(1,1024),Q(1,256),Q(1,16)]:
  Z=[vvmap(x,n,r,u)[0]for x,(n,r)in zip(txt,D)]; fs,_=run(*Z,u)
  f0=params(fs[0])[0];P=[params(fs[1][k:k+4])for k in range(0,16,4)];f=[a for a,*_ in P]; f1=max(f)
  ww=[9,3,3,1]; fp2=sum(k*z*z for k,z in zip(ww,f));fp=root_cap(fp2)
  assert f0==sum(k*z for k,z in zip(ww,f))
  assert f1<1 and fp<1
  if not u:
   assert f0==Q(5,2) and fp2==Q(1427,3072)
   assert f==list(map(Q,('43/384','71/384','71/384','49/128')))
  out=dict(u=str(u),Frobenius_f=str(f0),fixed_f=str(f1),fixed_class_f=list(map(str,f)),profile_squared=str(fp2),
           exact_class_coefficients=[[str(x) for x in h]for h in P])
  def rbound(x):
   # Outward rounding to a tenth, then verify every advertised bound directly.
   z=Q(int(np.ceil(10*float(x))),10)
   while z<x:z+=Q(1,10)
   return z
  if u:
   o=prev[u]; h0=max(map(Q,o['frobenius_exact_eigenvalues']))+max(map(Q,o['frobenius_perturbation_eigenvalues']))
   H=[max(map(Q,e))+max(map(Q,p))for e,p in zip(o['fixed_exact_eigenvalues'],o['fixed_perturbation_eigenvalues'])]
   h1=max(H);hp=Q(o['hp_exact'])
   rf=root_cap(1+h0/(u*u*(f0-1)));ri=root_cap(max(Q(1),max(h/(u*u*(1-z))for h,z in zip(H,f))))
   rp=root_cap(max(Q(1),hp/(u*u*(1-fp))))
   r0,r1,q=[rbound(z)for z in [rf,ri,rp]]
   base=Q(int(np.ceil(1000*float(f0)**.25)),1000);assert base**4>=f0
   out.update(Frobenius_prefactor=str(r0),fixed_entry_prefactor=str(r1),variance_profile_sqrt_prefactor=str(q),Frobenius_base_per_binary_level=str(base),fixed_class_forcing_caps=list(map(str,H)))
  print({k:v if k not in ('Frobenius_f','fixed_f','profile_squared')else float(Q(v))for k,v in out.items()if k not in ('exact_class_coefficients','fixed_class_f','fixed_class_forcing_caps')},flush=True);data.append(out)
 Path('verify-D843-separable-variance-propagation.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':main()
