from itertools import product
from random import Random
from collections import Counter
import json

# F128 = F2[z]/(z^7+z+1), irreducibility checked by prime-degree test.
POL=131
def mul(x,y):
    p=0
    while y:
        if y&1:p^=x
        x<<=1
        if x&128:x^=POL
        y>>=1
    return p
def powf(x,n):
    a=1
    while n:
        if n&1:a=mul(a,x)
        x=mul(x,x);n>>=1
    return a
assert powf(2,128)==2 and POL&1 and POL.bit_count()%2
def span(B):
    D={0:0}
    for b in B:
        i=len(D)
        D|={v^b:m+i for v,m in D.items()}
    return D
def rep(x,U):return min(x^u for u in U)
z=2; zi=powf(z,126)
A=span([1,z,mul(z,z)]);X=span([1,zi]);C=span([1,z,mul(z,z),zi]);V=(0,1)
assert A!=X and len(A)==8 and len(X)==4 and len(C)==16
assert all(mul(a,x) in C for a,x in product(A,X))
pi=lambda x,U: (U[x].bit_count()-(U[x]&1))&1
def tile(a0,x0,g,a,x,b,u):
    return a0^a,g^b^mul(a,x0), x0^x,g^u^mul(a0,x0)^mul(a0,x)
def owner(a,b,x,y):
    a0=rep(a,A); x0=rep(x,X);ab=a^a0; xb=x^x0
    gamma=rep(b^mul(ab,x0),C)
    beta=b^mul(ab,x0)^gamma
    ups=y^gamma^mul(a0,x0)^mul(a0,xb)
    return (a0,x0,gamma),(ab,xb,beta,ups)
R=Random(306)
tiles=0; edges=0; ordered=0; fibers=Counter()
for _ in range(10):
    a0=rep(R.randrange(128),A);x0=rep(R.randrange(128),X);g=rep(R.randrange(128),C)
    seen=set()
    for a,x,b in product(A,X,C):
        u=b^mul(a,x)
        output=tile(a0,x0,g,a,x,b,u)
        assert output[3]==(mul(output[0],output[2])^output[1])
        assert owner(*output)==((a0,x0,g),(a,x,b,u))
        assert output not in seen;seen.add(output)
    assert len(seen)==512
    edges+=len(seen);tiles+=1
    S=set()
    for t in (0,1):
        s=(1,z)[t];r=(1,zi)[t];Rv={0,r}
        assert mul(s,r)==1 and pi(s,A)==pi(r,X)==t
        for xc,ac,bc in product({rep(x,Rv) for x in X},A,C):
            if (pi(ac,A)^pi(xc,X))!=t:continue
            def ep(u):
                av=ac^mul(s,u);xv=xc^mul(r,u)
                bv=bc^mul(mul(s,xc),u) # d=1 has zero polar form
                return av,xv,bv,bv^mul(av,xv)
            for u in V:
                av,xv,bv,uv=ep(u)
                physical=tile(a0,x0,g,av,xv,bv,uv)
                assert physical in seen and physical not in S
                S.add(physical)
                other=u^1
                _,xz,_,yz=ep(other)
                sigma=pi(xz,X)^pi(av,A); off=yz^mul(av,xz)^bv
                assert sigma==0 and off==other
                ordered+=1
    assert S==seen
# Count one map's full address fibers, no data evaluation.
for a,x,b,u in product(A,X,C,C):
    sigma=pi(x,X)^pi(a,A); off=u^b^mul(a,x)
    fibers[sigma,off]+=1
assert set(fibers.values())=={256} and len(fibers)==32
# Independent binary-polar unit check in dimension three over F128.
b0=(1,2,4)
def bits(z):return tuple(z>>i&1 for i in range(3))
def emb(x):
    p=0
    for bit,u in zip(bits(x),b0):
        if bit:p^=u
    return p
def h(z):
    p=0
    for i,j in product(range(3),repeat=2):
        if i<j and bits(z)[i] and bits(z)[j]:p^=mul(b0[i],b0[j])
    return p
for d in range(8):
    E=set()
    for u in range(8):
        v=u^d
        e=mul(emb(d),emb(v))^h(v)^h(u)
        const=mul(emb(d),emb(d))^h(d)
        for i in range(3):
            if bits(d)[i] and bits(u)[i]:const^=mul(b0[i],b0[i])
        assert const==e
        E.add(e)
    assert len(E)<=2**d.bit_count()
# Numerical gaps checked by signed integer powers/rationals.
assert 3**81<2**129
assert 820**2*21 <471*3*10**4 # 820^2*(2.1e-8)/3 < .00471
print(json.dumps(dict(status='PASS',tile_dimensions=[3,2,4],toy_m=7,tile_samples=tiles,
                      incidence_pairs=edges,ordered_crossings=ordered,full_fiber_count=len(fibers),
                      fiber_size=256,binary_polar_fixtures=64),indent=2))
