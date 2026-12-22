#!/usr/bin/env python3
"""Independent Arb/FLINT replay of the actual-RNE triplet entrance certificate."""
from pathlib import Path
src=Path('verify_D1147_B_subcritical_independent_arb.py').read_text()
exec(src[:src.index('p,v0,v1=get()')])
p,v0,v1=get();q=1-p;D0=34
s0=arb(165).sqrt()/768;s=s0*(1<<17);sd=[(s*s+v0).sqrt(),(s*s+v1).sqrt()]
path=base/'certify_pairwise_rne_only_3plus1_regrouping.json'
d=json.loads(path.read_text())
assert d['input']['mu']=='0.875' and len(d['stages'])==D0 and s>2100 and s<2193
R=max(int((8*x).floor().unique_fmpz())for x in sd)+5
assert R==d['input']['R']
P2=arb(2).sqrt();tail=(2*arb(2193)+2*arb(2)/8)*(-arb(32)).exp()/(2*arb.pi()).sqrt()
assert tail<arb('1e-9')
A=[0]*(2*R+1);mu=arb(7)/8
for beta,pb in enumerate([p,q]):
 lb=-R+((-R-beta)%2)
 cdf=lambda k:(1+((k-mu)/(sd[beta]*P2)).erf())/2
 prev=cdf(lb-1)
 for k in range(lb,R+1,2):
    new=cdf(k+1)
    z=(Q*pb*(new-prev)).floor().unique_fmpz()
    assert z is not None and z>=0
    A[k+R]=int(z);prev=new
A[R]+=Q-sum(A);lo=-R
pin=sha256(json.dumps([lo,A],separators=(',',':')).encode()).hexdigest()
assert pin==d['input_sha256']
delta=Fraction(1,10**8)
root=None
for k,e in enumerate(d['stages']):
    s1=s/arb(2**k).sqrt()
    if s1>256 and s1/P2<256:
       assert root is None;root=k
       delta+=Fraction(32768,2100**3)
    v=[sum(l for i,l in enumerate(A,lo)if i%4==j)for j in range(4)]
    m=abs(v[0]-v[2])+abs(v[1]-v[3])
    assert Fraction(m,Q)<=Fraction(e['phase'])
    t=fmpz_poly(A)**2
    J=[0]*len(A)
    for i,zz in enumerate(t):
       a,r=divmod(i+2*lo,2);j=a+((a&1) and r)
       J[j-lo]+=int(zz)
    assert sum(J)==Q*Q and max(map(int,t))<=Q*Q
    clip=sum(abs(i)for i in range(lo,lo+len(A)))
    delta=outward(min(2,1+Fraction(m,Q)+2*delta)*delta+Fraction(clip,Q))
    assert delta<=Fraction(e['radius'])
    J=[z//Q for z in J];J[-lo]+=Q-sum(J)
    a=0;b=len(J)
    while a<b and J[a]==0:a+=1
    while b>a and J[b-1]==0:b-=1
    A=J[a:b];lo+=a
assert root is not None and A==d['final_counts'] and lo==d['final_lo']
def f(k):
    u=abs(k)
    if u<4:return (0,1,3,7)[u]
    if u<=8:return 4*(u-2)
    if u<=16:return 4*u-10
    return 4*(u-3)
assert max(abs(f(k+1)-f(k))for k in range(-20,20))==4
S=Fraction(sum(f(k)*q for k,q in enumerate(A,lo)),4*Q)+delta
assert S<=Fraction(d['strict_upper']) and S<Fraction(1,68)
n=dict(source_pin=sha256(path.read_bytes()).hexdigest(),initial_pin=pin,certified_floors=2*R+1,
       scale='sqrt(165)/768',initial_steps=D0,high_stage_exit_index=root,final_upper=str(S),final_upper_float=float(S),
       scope='finite certificate only')
v=json.dumps(n,indent=2)+'\n';Path('verify-D1193-B-RNE-triplet-entrance-independent-Arb.json').write_text(v)
print(v,sha256(v.encode()).hexdigest())
