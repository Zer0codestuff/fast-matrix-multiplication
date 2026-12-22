"""Finite QA for Teichmuller lift and bounded-borrow exponent support."""
from itertools import product
from math import comb

def gr(p,m,L,lo):
    B=p**m;q=p**L;size=B**L
    def unpack(x):return [(x//B**i)%B for i in range(L)]
    def pack(v):return sum(u% B *B**i for i,u in enumerate(v))
    X=list(map(unpack,range(size)))
    def add(a,b):return pack([x+y for x,y in zip(X[a],X[b])])
    def neg(a):return pack([-x for x in X[a]])
    def mul(a,b):
        Z=[0]*(2*L-1)
        for i,j in product(range(L),repeat=2):Z[i+j]+=X[a][i]*X[b][j]
        for i in range(2*L-2,L-1,-1):
            for j,u in enumerate(lo):Z[i-L+j]-=Z[i]*u
        return pack(Z[:L])
    def pw(a,e):
        b=1
        while e:
            if e&1:b=mul(a,b)
            a=mul(a,a);e>>=1
        return b
    def redkey(x):return sum(z%p*p**i for i,z in enumerate(X[x]))
    teich={}
    for x in range(size):
        y=pw(x,q**(m-1)); z=redkey(x)
        assert redkey(y)==z and pw(y,q)==y
        assert teich.setdefault(z,y)==y
    assert len(set(teich.values()))==q
    tests=0
    for x,y in product(teich.values(),repeat=2):
        u=add(x,neg(y));v=teich[redkey(u)];assert pw(u,q**(m-1))==v
        for e in range(1,q-1):
            E=e*q**(m-1);exp=0
            for r in range(E+1):
                c=comb(E,r)%B
                if c:exp=add(exp,mul(c,mul(pw(x,r),pw(neg(y),E-r))))
            assert exp==pw(v,e);tests+=1
    print(f"GR({B},{L}) Teich {q}, all point pairs, {tests} exact translated powers including all poles")

def binary_borrow(L,a,m):
    q=1<<L;s=(1<<a)-1;B=2*(m-1);tests=0;worst=0
    for e in range(s,q-1,s):
        E=e<<(L*(m-1))
        for r in range(E+1):
            v=r.bit_count()+(E-r).bit_count()-E.bit_count()
            if v>=m:continue
            u=r%(q-1)
            assert not r or u
            # Explicit subtraction-borrow indicators. Outside the marked
            # positions the literal bit of r is under that of E.
            bite=0;flag=0;masked=0;extra=0
            for j in range(E.bit_length()+1):
                a0=(E>>j)&1;b0=(r>>j)&1
                new=int(a0< b0+flag)
                if flag or new:
                    masked|=b0<<j;extra+=b0
                flag=new
            assert not flag and extra<=B
            g=(r^masked)>>(L*(m-1))
            assert (g&e)==g and (r^masked)==g<<(L*(m-1))
            assert (u&~g).bit_count()<=B
            worst=max(worst,(u&~g).bit_count());tests+=1
    print(f"L={L}, a={a}, modulus 2^{m}: {tests} binomial support checks, peak digit excess {worst} / {B}, no positive exponent folded to q−1")

gr(2,2,3,(1,1,0))
gr(2,3,3,(1,1,0))
binary_borrow(6,3,2)
binary_borrow(9,3,2)
