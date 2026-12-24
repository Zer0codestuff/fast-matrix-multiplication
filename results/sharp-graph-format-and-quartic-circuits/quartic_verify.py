#!/usr/bin/env python3
from fractions import Fraction as F
import json
a,b,l,s,t,h,K=map(F,("79/100","83/100","96/125","3/10","2/5","351/500","99/70"))
assert 2*s+t==1 and K*K>2
v=[(F(1),F(0),F(0)),(F(0),F(1),F(0)),(F(0),F(0),F(1)),(K*b/(a+K*b),a/(a+K*b),F(0)),(F(0),4*(t-s)*l/(K*b+4*(t-s)*l),K*b/(K*b+4*(t-s)*l))]
def enc(x): return str(x)
ledger=[]
for P,Q,R in v:
    assert min(P,Q,R)>=0 and P+Q+R==1
    L=a*P+b*Q+l*R
    D=min(a*P+K*b*Q+4*s*l*R,2*a*P+4*t*l*R)
    slack=4*L*L*(1-L*L)-D*D
    assert 0<L<1 and 0<=D and D*D<=2*L*L and slack>0
    ledger.append([enc(x) for x in (P,Q,R,L,D,slack)])
A=1-(h/a)**2;B=1-(h/b)**2
assert 0<A<B<1-2*A<1
ends=[]
for r in (B,1-2*A):
    rad=4*((1-A)*(A+r)-r*r)
    rest=(h/l)**2-(9+7*r)/25
    assert rad>0 and rest>0
    slack=F(80,625)*rad-rest*rest
    assert slack>0
    ends.append([enc(x) for x in (r,rad,rest,slack)])
controls=0
for n in range(2,32):
  for i in range(n):
    for j in range(n-i):
      p,q,r=F(i,n),F(j,n),F(n-i-j,n)
      if r==1: continue
      # symbolic disphenoid distances squared and heavy-triangle coordinate identities
      A2,B2,C2=4*(1-p),4*(1-q),4*(1-r)
      assert A2+B2+C2==8
      u2=(q-p)**2/(1-r);v2=1+3*r-u2
      assert v2>=0
      assert C2/4+u2+v2==(A2+B2)/2
      assert (1-r)*v2==1+2*r-3*r*r-(q-p)**2
      g2=s*s-t*t/4
      assert 4*g2*(1-r)+t*t*(1+3*r)==(9+7*r)/25
      assert (4*t)**2*g2==F(80,625)
      if p>=A and q>=A:
        assert (1-r)*v2>=4*((1-A)*(A+r)-r*r)
      controls+=1
print(json.dumps({"vertex_rational":ledger,"geometry_endpoint_rational":ends,"triangle_symbolic_rational_controls":controls,"upper":enc(1/h)},sort_keys=True,indent=2))
