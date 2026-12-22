#!/usr/bin/env python3
"""Independent B §4 certificate: Arb error function, FLINT polynomial count convolution."""
from flint import arb,ctx,fmpz_poly
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import json
ctx.prec=420
base=Path('../astra-B/sparse-cycle-amplification')
stem='certify_pure_pairwise_subcritical_growing_precision_wrong_ulp'
D=32;Q=1<<80;T=10**100
def outward(x):
 return Fraction(-((-x.numerator*T)//x.denominator),T)
def h(x):return sha256(Path(x).read_bytes()).hexdigest()
def get():
 p=1/arb(2).sqrt();q=1-p;A=p*p+q*q;B=2*p*q
 c0=p*p/2;c1=q*q/2
 g0=1-(c0/2+B/4)/p;g1=-(c1/2+B/4)/p
 j0=-c0/A;j1=1-c1/A
 vg=(B-A)/(12*p);vj=-arb(1)/6
 d=g0*j1-g1*j0
 return p,(vg*j1-vj*g1)/d,(g0*vj-j0*vg)/d
p,v0,v1=get();q=1-p
s0=arb(55).sqrt()/192;s=s0*(1<<16);sd=[(s*s+v0).sqrt(),(s*s+v1).sqrt()]
R=int((8*sd[0]).floor().unique_fmpz())+5
assert R==20256 and (8*sd[1]).floor().unique_fmpz()==R-5
P2=arb(2).sqrt();tail=(2*arb(2532)+2*arb(2)/8)*(-arb(32)).exp()/(2*arb.pi()).sqrt()
assert tail<arb('1e-9')
out=[]
for odd in [False,True]:
 path=base/(stem+('_odd'if odd else '')+'.json')
 d=json.loads(path.read_text())
 mu=arb(1 if odd else -3)/4
 A=[0]*(2*R+1)
 floors=0
 for beta,pb in enumerate([p,q]):
  lb=-R+((-R-beta)%2)
  cdf=lambda k:(1+((k-mu)/(sd[beta]*P2)).erf())/2
  prev=cdf(lb-1)
  for k in range(lb,R+1,2):
   new=cdf(k+1)
   z=(Q*pb*(new-prev)).floor().unique_fmpz()
   assert z is not None and z>=0
   A[k+R]=int(z);floors+=1;prev=new
 A[R]+=Q-sum(A);lo=-R
 pin=sha256(json.dumps([lo,A],separators=(',',':')).encode()).hexdigest()
 assert pin==d['initial_vector_sha256']
 delta=Fraction(1,10**8)
 for k,e in enumerate(d['stages']):
    if k==d['entry_stage']:
       assert s>arb(2500)
       tr=s/arb(2**k).sqrt()
       assert tr>256 and tr/P2<256
       delta+=Fraction(32768,2500**3)
    v=[sum(l for i,l in enumerate(A,lo)if i%4==j)for j in range(4)]
    assert v==e['phase_int_counts']
    m=abs(v[0]-v[2])+abs(v[1]-v[3])
    t=fmpz_poly(A)**2
    J=[0]*len(A)
    for i,zz in enumerate(t):
       a,r=divmod(i+2*lo,2);j=a+((a&1) and r)
       J[j-lo]+=int(zz)
    assert sum(J)==Q*Q and max(map(int,t))<=Q*Q
    clip=sum(abs(i)for i in range(lo,lo+len(A)))
    delta=outward(min(2,1+Fraction(m,Q)+2*delta)*delta+Fraction(clip,Q))
    # Receipt's 80-digit per-primitive ceiling is slightly looser than
    # our deliberately differently rounded 100-digit combined step.
    assert delta<=Fraction(e['radius'])
    J=[z//Q for z in J];J[-lo]+=Q-sum(J)
    a=0;b=len(J)
    while a<b and J[a]==0:a+=1
    while b>a and J[b-1]==0:b-=1
    A=J[a:b];lo+=a
    if k+1<D:assert lo==d['stages'][k+1]['support_lo'] and lo+len(A)-1==d['stages'][k+1]['support_hi']
 assert A==d['final_counts'] and lo==d['final_lo']
 g=lambda k:(0,1,3,7)[abs(k)] if abs(k)<4 else 4*(abs(k)-2)
 f=sum(g(k)*a for k,a in enumerate(A,lo))
 assert f==d['final_f_times_4Q'] and delta+Fraction(f,4*Q)<Fraction(1,44)
 out.append(dict(odd=odd,arithmetic_source_sha=h(path),initial_digest=pin,certified_floors=floors,
                 radius_independent=str(delta), final_f_times_4Q=f, all_32_phase_receipts_pass=True,
                 strict_upper_float=float(delta+Fraction(f,4*Q))))
z=json.dumps(out,indent=2)+'\n';Path('verify-D1147-B-subcritical-independent-Arb.json').write_text(z)
print(z,sha256(z.encode()).hexdigest())
