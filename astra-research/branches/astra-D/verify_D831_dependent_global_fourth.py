#!/usr/bin/env python3
"""D829 with full conditional SR across child/input arithmetic, no independence."""
from verify_D829_global_quartic_finite_precision import *
def main():
 texts=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP']
 Gs,Os=zip(*(trace(raw,n,r) for raw,(n,r) in zip(texts,[(16,48),(16,48),(48,16)])))
 out=[];r0=max(sum(bool(t) for t in w)for w,_ in Os[2]);assert r0==20
 for w0,R in [(Q(1,1024),1),(Q(1,2048),1)]+[(Q(1,16),k)for k in (64,128,256,512,1024,2048,4096)]+[(Q(1,2048),8192),(Q(1,256),65536)]:
  u=w0/R;c,p,d,a,_=run(Gs,Os,texts,u,independent=False)
  assert (R==1 or R>=56)
  vp=56 if R==1 else 1
  p/=w0;d/=w0
  best=None
  for eps in [Q(j,128)for j in range(1,64)]:
   ca=root_cap((1+eps)*c**4,4)
   z=Q(3,2)*(6+4/eps)*r0*vp**2*c**4
   if ca**4+6*ca**2*a**2+4*ca*a**3+a**4>=1:continue
   def valid(C):
    s=root_cap(ca**4*C**4+z*C*C,4);x=root_cap(s**4+4*p*s**3+6*p*p*s*s+p**4,4);y=a*C+d
    return x**4+6*x*x*y*y+4*x*y**3+y**4<=C**4
   lo,hi=2,4
   while not valid(hi):hi*=2
   while lo+1<hi:
    md=(lo+hi)//2
    if valid(md):hi=md
    else:lo=md
   assert valid(hi)
   record=(hi,eps,ca,z)
   if best is None or record<best:best=record
  K=dict(max_multiplication_u=str(w0),min_precision_ratio=R,max_linear_u=str(u),
         global_C=best[0]if best else None,rigorous_rationals=list(map(str, tuple(best[1:])+(p,d,a)))if best else None)
  print(K,flush=True);out.append(K)
 Path('verify-D831-dependent-global-fourth.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
