#!/usr/bin/env python3
"""Independent delta audit: same pinned initial distribution, exact polynomial rounding after +1."""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from flint import fmpz_poly
import json,sys
base=Path('../astra-B/sparse-cycle-amplification')
sys.path.insert(0,str(base))
from certify_pure_pairwise_subcritical_growing_precision_wrong_ulp import initial
p=base/'certify_pairwise_sparse_odd_activation.json'
ref=json.loads(p.read_bytes())
Q=1<<80
T=10**100
def up(x):return Fraction(-((-x.numerator*T)//x.denominator),T)
def step(lo,A,d):
    v=[sum(l for i,l in enumerate(A,lo)if i%4==j)for j in range(4)]
    phi=Fraction(abs(v[0]-v[2])+abs(v[1]-v[3]),Q)
    C=[0]*len(A)
    for k,q in enumerate(fmpz_poly(A)**2,2*lo):
        w,r=divmod(k,2);j=w+((w&1) and r)
        C[j-lo]+=int(q)
    assert sum(C)==Q**2
    C=[x//Q for x in C]
    C[-lo]+=Q-sum(C)
    a=next(j for j,x in enumerate(C)if x)
    b=max(j for j,x in enumerate(C)if x)+1
    d=up(min(Fraction(2),1+phi+2*d)*d+Fraction(sum(abs(k)for k in range(lo,lo+len(A))),Q))
    return lo+a,C[a:b],d
a0=base/'certify_pure_pairwise_subcritical_growing_precision_wrong_ulp.json'
R=json.loads(a0.read_text())
lo,A,_=initial(False)
assert sha256(json.dumps([lo,A],separators=(',',':')).encode()).hexdigest()==R['initial_vector_sha256']
check={}
d=Fraction(1,10**8)
for k in range(30):
    if k==R['entry_stage']:d+=Fraction(32768,2500**3)
    lo,A,d=step(lo,A,d)
    assert d<=Fraction(R['stages'][k]['radius'])
    if k+1 in [26,28,30]:check[k+1]=(lo,A.copy(),d)
out=[]
for d0,expected in zip(ref,(3,4,6),strict=True):
 k=d0['before'];lo,A,d=check[k]
 assert d<=Fraction(d0['input_radius'])
 assert 2**(k-(32-6))==d0['activation_H_multiple']
 lo+=1
 def f(k):
    u=abs(k)
    return (0,1,3,7)[u]if u<4 else 4*(u-2)
 for j in range(expected):
    lo,A,d=step(lo,A,d)
    t=Fraction(sum(f(k)*q for k,q in enumerate(A,lo)),4*Q)+d
    assert t<=Fraction(d0['stages'][j]['upper'])
    if j<expected-1:assert t>Fraction(1,44)
 assert t<Fraction(1,44)
 out.append(dict(read_after_even_levels=k,width_multiple=2**(k-26),shift=1,
                 higher_odd_levels=expected,certified_upper=str(t),upper_float=float(t)))
s=json.dumps(dict(scope='finite certificate and parity routing only',certificate_sha=sha256(p.read_bytes()).hexdigest(),results=out),indent=2)+'\n'
target=Path('verify-D1176-B-sparse-odd-activation-audit.json');target.write_text(s)
print(s,sha256(s.encode()).hexdigest())
