from random import Random
from itertools import product

def pmod(x,p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length()-p.bit_length())
    return x

def gf(n,poly):
    q=1<<n
    def raw(x,y):
        a=0
        while y:
            if y&1:a^=x
            y>>=1; x<<=1
            if x&q:x^=poly
        return a
    for g in (2,3,5,7,9,13,31):
        exp=[]; log=[-1]*q; x=1
        while log[x]<0:
            log[x]=len(exp);exp.append(x);x=raw(x,g)
        if len(exp)==q-1 and x==1:
            break
    else: raise AssertionError("not a field, or no generator found")
    exp*=2
    return q, lambda a,b: exp[log[a]+log[b]] if a and b else 0, lambda a: exp[q-1-log[a]]

def inv_graph(q,mul,inv,flags,project,c):
    dim=1<<c; low_mask=dim-1; pic={}
    H=[0]*(dim*dim)
    for s in range(1,q):
        a,b=flags(s),flags(inv(s))
        H[a*dim+b]+=1
        if a==b and a==project(s):
            pic.setdefault(a,[]).append(s)
    for j in range(2*c):
        k=1<<j
        for base in range(0,len(H),2*k):
            for i in range(base,base+k):
                a,b=H[i],H[i+k];H[i],H[i+k]=a+b,a-b
    assert H[0]==q-1 and all(v*v<=4*q for v in H[1:])
    for t,ss in pic.items():
        lhs=len(ss)*dim*dim
        rhs=sum(((-1)**(((a&t).bit_count()+(b&t).bit_count())&1))*H[a*dim+b]
                for a,b in product(range(dim),repeat=2))
        assert lhs==rhs
        assert all(project(s)==project(inv(s))==t for s in ss)
    return pic,len(H)-1,min(len(ss) for ss in pic.values())

Z=(0,0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mm(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def sum_ring(xs):
    a=Z
    for x in xs:a=add(a,x)
    return a

def ring_width2(rows,cols,ab,uv,cache):
    xs=sum_ring(rows[a][0] for a in ab); ys=sum_ring(cols[x][0] for x in uv)
    common=mm(xs,ys)
    def bank(li,pj,side):
        key=(li,pj,side)
        if key not in cache:
            a,b=rows[li]; u,v=cols[pj]
            cache[key]=mm(sub(a,b),u) if side==0 else mm(a,add(u,v))
        return cache[key]
    for i,li in enumerate(ab):
        pj=uv[i]
        a,b=rows[li];u,v=cols[pj]
        value=sub(common,mm(add(sub(xs,a),b),sub(sub(ys,u),v)))
        for j in range(len(ab)):
            if j!=i:
                value=sub(sub(value,bank(li,uv[j],0)),bank(ab[j],pj,1))
        assert value==add(mm(a,u),mm(b,v))

def small(n,pol,ring):
    q,mul,inv=gf(n,pol)
    pi=lambda s:s&1
    V=(0,1)
    directions,characters,mincount=inv_graph(q,mul,inv,pi,pi,1)
    assert set(directions)=={0,1}
    S={0};D={0,1}
    rng=Random(910+q)
    onmask_cross=0;counts={}
    rg=([[(tuple(rng.randint(-3,3) for _ in range(4))) for _ in range(2)] for _ in range(q*q)],
        [[(tuple(rng.randint(-3,3) for _ in range(4))) for _ in range(2)] for _ in range(q*q)]) if ring else None
    cache={};used=set()
    for a,b,x,y in product(range(q),repeat=4):
        # Exhaustive combinatorial pool cardinality, while q<=64.
        if pi(a^x):continue
        off=y ^ mul(a,x) ^ b
        if off in D:counts[off]=counts.get(off,0)+1
    assert counts=={off:q**3//2 for off in D}
    seen=set()
    for a0,x0 in product(range(q),repeat=2):
        if (a0,x0) in seen:continue
        t=pi(a0^x0)
        # One direction must be fixed for whole type, not for individual cosets.
        s=directions[t][0]
        u=inv(s)
        aa=[a0^mul(s,v) for v in V];xx=[x0^mul(u,v) for v in V]
        for a,x in zip(aa,xx):
            assert pi(a^x)==t and (a,x) not in seen;seen.add((a,x))
        for beta in range(q):
            bb=[beta^mul(mul(s,v),x0) for v in V]
            yy=[mul(a,x)^b for a,x,b in zip(aa,xx,bb)]
            ab=[a*q+b for a,b in zip(aa,bb)];uv=[x*q+y for x,y in zip(xx,yy)]
            for i,j in product(range(len(V)),repeat=2):
                typ=pi(aa[i]^xx[j]);off=yy[j]^mul(aa[i],xx[j])^bb[i]
                if i==j:
                    assert typ==t and off==0 and (ab[i],uv[j]) not in used
                    used.add((ab[i],uv[j]))
                else:
                    assert typ in S and off in D
                    assert off==mul(V[i]^V[j],V[j])
                    if not off:onmask_cross+=1
            if rg:ring_width2(*rg,ab,uv,cache)
    assert len(seen)==q*q and len(used)==q**3 and onmask_cross==q**3//2
    print(f"q={q} odd degree={n&1} Fourier coeff={characters} min directions={mincount} physical={len(used)} pool/type/offset={q**3//2} on-mask cross={onmask_cross} ring outputs={len(used) if ring else 0} bank keys={len(cache)}")

def rr_patch():
    n=16;q,mul,inv=gf(n,0x1100B)
    # P(X)=X^4+X+1 is a degree-four place of F2(X). A=(m-2)∞,
    # B=∞, E of degree m, so evaluation of A+B at E is injective.
    pi=lambda s:pmod(s,0x13)
    flags=lambda s:pi(s)|((s>>(n-1))<<4)
    V=(0,1,2,3);D={mul(v^u,v) for u,v in product(V,repeat=2) if u!=v}
    directions,characters,mincount=inv_graph(q,mul,inv,flags,pi,5)
    assert set(directions)==set(range(16))
    for t,ss in directions.items():
        for s in ss:
            u=inv(s)
            for v in V:
                assert pi(mul(s,v))==pi(mul(u,v))
                residue = 0
                for bit in range(4):
                    if (pi(v)>>bit)&1: residue ^= t<<bit
                assert pi(mul(s,v)) == pmod(residue,0x13)
    rng=Random(910)
    for _ in range(10000):
        a0,x0,beta=(rng.randrange(q) for _ in range(3));t=pi(a0^x0)
        s=directions[t][0];u=inv(s)
        aa=[a0^mul(s,v) for v in V];xx=[x0^mul(u,v) for v in V]
        bb=[beta^mul(mul(s,v),x0) for v in V];yy=[mul(a,x)^b for a,x,b in zip(aa,xx,bb)]
        assert len(set(aa))==len(set(xx))==len(V)
        for i,j in product(range(len(V)),repeat=2):
            typ=pi(aa[i]^xx[j]);off=yy[j]^mul(aa[i],xx[j])^bb[i]
            if i==j:
                assert typ==t and off==0
            else:
                lam=V[i]^V[j]
                assert typ==t^pi(mul(u,lam))
                assert off==mul(lam,V[j]) and off in D
    print(f"q={q} actual genus-zero RR product patch, Fourier checks={characters}, min inverse directions={mincount}, physical matching scouts=10,000, no errors")

small(4,0x13,True)
small(5,0x25,True)
small(6,0x43,False)
rr_patch()
