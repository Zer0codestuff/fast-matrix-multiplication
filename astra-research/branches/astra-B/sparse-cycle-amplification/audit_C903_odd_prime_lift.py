"""Independent GR(9,4) and cyclic-carry replay for C903 §§1–3."""
from itertools import product
from random import Random
from pathlib import Path
import math,json
HERE=Path(__file__).parent
p=3;L=4;q=p**L;mod=9
# x^4 + x + 2 is irreducible modulo 3. Verify, then use its lift directly.
def evalp(f,x):
    r=0
    for v in reversed(f):r=(r*x+v)%p
    return r
f=[2,1,0,0,1]
assert all(evalp(f,x) for x in range(p))
for a,b in product(range(p),repeat=2):
    if any((x*x+a*x+b)%p==0 for x in range(p)):continue
    tmp=f.copy()
    for j in (4,3,2):
        c=tmp[j];tmp[j-2]=(tmp[j-2]-c*b)%p;tmp[j-1]=(tmp[j-1]-c*a)%p
    assert any(tmp[:2])
Z=(0,)*L;ONE=(1,0,0,0)
def mul(a,b,M=mod):
    w=[0]*(2*L-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):w[i+j]+=x*y
    for j in range(2*L-2,L-1,-1):
        w[j-L]-=2*w[j];w[j-L+1]-=w[j]
    return tuple(x%M for x in w[:L])
def pw(a,k,M=mod):
    v=ONE
    while k:
        if k&1:v=mul(v,a,M)
        k//=2;a=mul(a,a,M)
    return v
def sub(a,b,M=mod):return tuple((x-y)%M for x,y in zip(a,b,strict=True))
def trace(a):return tuple(sum(pw(a,p**j)[i]for j in range(L))%mod for i in range(L))
F=list(product(range(p),repeat=L))
draw={a:pw(a,q)for a in F}
assert len(set(draw.values()))==q
for a,t in draw.items():
    assert pw(t,q)==t and tuple(x%p for x in t)==a
    val=trace(t)
    assert val[1:]==(0,0,0)
assert trace(ONE)==(L,0,0,0)
e_list=list(range(8,q-1,8));units=0;ident=0
for a,b in product(F,repeat=2):
    raw=sub(draw[a],draw[b])
    expected=draw[sub(a,b,p)]
    assert pw(raw,q)==expected
    for e in e_list:
        assert pw(raw,q*e)==pw(expected,e);ident+=1
    if a!=b:
        assert pw(raw,(q-1)*p)==ONE;units+=1
def dgs(x,b):
    v=[]
    for _ in range(b):v.append(x%p);x//=p
    assert x==0
    return v
def check_carry(L,a,m,e,r):
    q=p**L;E=q**(m-1)*e
    assert 0<=r<=E
    k=L*m
    R,T=dgs(r,k),dgs(E,k)
    b=0;marked=set();num=0
    for j,(x,y) in enumerate(zip(R,T)):
        B=int(x+b>y)
        if b or B:marked.add(j)
        num+=B;b=B
    assert not b
    if num>=m:return False,False
    e2=sum(x*p**(j-(m-1)*L)for j,x in enumerate(R)if j not in marked and x)
    assert all(x<=y for x,y in zip(dgs(e2,L),dgs(e,L)))
    delta=sum(R[j]for j in marked)
    assert delta<=2*(m-1)*(p-1)
    tail=0 if r==0 else 1+(r-1)%(q-1)
    assert sum(max(x-y,0)for x,y in zip(dgs(tail,L),dgs(e2,L)))<=delta
    if a>2*(m-1):
        assert tail<q-1
    return True,tail==q-1
eligible=0;zeros=0
for e in e_list:
    for r in range(q*e+1):
        yes,z=check_carry(L,2,2,e,r);eligible+=yes;zeros+=z
# Sample many surviving coefficients with and without forced carries at large width.
rng=Random(17816);large=0;largezeros=0
for L,a,m in [(8,4,2),(12,6,3),(20,10,5)]:
    q=p**L;s=p**a-1
    for _ in range(4000):
        e=s*rng.randrange(1,(q-1)//s)
        es=dgs(e,L)
        rd=[rng.randint(0,v)for v in es]
        for j in rng.sample(range(L),rng.randrange(m)):
            rd[j]=rng.randrange(p)
        r=sum(v*p**(j+(m-1)*L)for j,v in enumerate(rd))
        if r>q**(m-1)*e:continue
        yes,z=check_carry(L,a,m,e,r);large+=yes;largezeros+=z
assert not largezeros and eligible and large
report=dict(prime=3,GR_characteristic=9,GR_degree=4,teich_normalizations=81*81,
            direct_gr_translated_powers=ident,nonzero_difference_unit_tests=units,
            small_eligible_binomial_exponents=eligible,small_retained_q_minus_1_exponents=zeros,
            large_eligible_folded_exponents=large,large_retained_q_minus_1_exponents=largezeros)
print(report)
(HERE/'AUDIT-C903-ODD-PRIME-LIFT-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
