#!/usr/bin/env python3
"""D829 with higher-precision linear maps; leaf multiplications have their own u."""
from verify_D829_global_quartic_finite_precision import *
def main():
 texts=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP']
 Gs,Os=zip(*(trace(raw,n,r) for raw,(n,r) in zip(texts,[(16,48),(16,48),(48,16)])))
 out=[]
 for u0,r in [(Q(1,16),k)for k in (64,128,256,512,1024,2048,4096)]+[(Q(1,2048),8192),(Q(1,256),65536)]:
  u=u0/r;c,p,d,a,_=run(Gs,Os,texts,u)
  assert 56*u<=u0
  # The variance-profile recurrence at linear precision u gives a normalized
  # forcing plateau <=56^2 u^2. The base w>=56*u dictates the bound w^2.
  p/=u0;d/=u0;no=max(sum(bool(t) for t in w)for w,_ in Os[2]);z=3*no*c**4
  def valid(C):
   s=root_cap(c**4*C**4+z,4);x=root_cap(s**4+4*p*s**3+6*p*p*s*s+p**4,4);y=a*C+d
   return x**4+6*x*x*y*y+4*x*y**3+y**4<=C**4
  cc=2
  while not valid(cc):cc+=1
  K=dict(max_multiplication_u=str(u0),min_precision_ratio=r,max_linear_u=str(u),
         global_C=cc,rigorous_rationals=list(map(str,(c,p,d,a,z))))
  print(K,flush=True);out.append(K)
 assert Q(10,3)**4 >= max(Q(4),60*Q(43,64)/(1-Q(43,64)))
 out.append(dict(exact_linear_maps=True,global_C='10/3'))
 Path('verify-D830-mixed-precision-global-fourth.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
