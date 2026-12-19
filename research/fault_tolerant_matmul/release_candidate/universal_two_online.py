"""Ring-independent 24-probe two-fault decoder, no division of ring elements."""
from verify import D,U,V,W,states,sign_normal
import itertools,json,random
from functools import lru_cache
cert=json.loads((D/'universal-two-boolean24.json').read_text())
H=cert['checks'];n=len(states);early=cert['first_universal_pair_checks']
columns=[tuple(sum(a[z%7]*b[z//7]*x for z,x in enumerate(v)) for a,b in H) for v in states]
columns.extend(tuple(int(k==j) for k in range(len(H))) for j in range(len(H)))
E=states+[(0,)*63]*len(H)
def bez(a,b):
    if b:
        d,y,x=bez(b,a%b);return d,x,y-(a//b)*x
    return abs(a),1 if a>=0 else -1,0
@lru_cache(None)
def inverse(i,j):
    u,v=columns[i],columns[j];g=0;w=[]
    for a,b in itertools.combinations(range(len(H)),2):
        z=u[a]*v[b]-v[a]*u[b]
        if not z:continue
        g,s,t=bez(g,z);w=[(a,b,p*s) for a,b,p in w if p*s]
        if t:w.append((a,b,t))
        if g==1:break
    assert g==1,(i,j)
    l=[0]*len(H);r=l.copy()
    for a,b,p in w:
        l[a]+=v[b]*p;l[b]-=v[a]*p
        r[a]-=u[b]*p;r[b]+=u[a]*p
    assert tuple(sum(c*x for c,x in zip(a,b)) for a,b in itertools.product((l,r),(u,v)))==(1,0,0,1)
    return [(k,x) for k,x in enumerate(l) if x],[(k,x) for k,x in enumerate(r) if x]
def correct(A,B,mul,add,neg,zero):
    """Flat row-major input and output, arbitrary exact associative ring."""
    assert len(A)==49 and len(B)==63
    def sc(k,x):
        if k<0:return neg(sc(-k,x))
        if not k:return zero
        if k==1:return x
        h=sc(k//2,x);h=add(h,h)
        return add(h,x) if k&1 else h
    def lin(cs,vs):
        s=zero
        for c,v in zip(cs,vs):
            if c:s=add(s,sc(c,v))
        return s
    def probe(a,b):
        lhs=[lin(a,A[j::7]) for j in range(7)];rhs=[lin(b,B[9*j:9*j+9]) for j in range(7)]
        true=lin([1]*7,(mul(x,y) for x,y in zip(lhs,rhs)))
        return add(lin((x*y for y in b for x in a),out),neg(true))
    p=[mul(lin(u,A),lin(v,B)) for u,v in zip(U,V)]
    out=[lin([w[k] for w in W],p) for k in range(63)]
    s=[probe(a,b) for a,b in H[:early]]
    if any(v!=zero for v in s):
        s.extend(probe(a,b) for a,b in H[early:])
        for i,j in itertools.combinations(range(len(E)),2):
            l,r=inverse(i,j)
            x=lin((t for k,t in l),(s[k] for k,t in l));y=lin((t for k,t in r),(s[k] for k,t in r))
            if all(add(sc(c,x),sc(d,y))==v for c,d,v in zip(columns[i],columns[j],s)):
                out=[add(z,neg(add(sc(e,x),sc(f,y)))) for z,e,f in zip(out,E[i],E[j])]
                break
        else:raise AssertionError('No valid support, contradicting the two-fault promise')
    return [out[7*k+i] for i in range(7) for k in range(9)]
def exercise(Q):
    zero=(0,)*4
    def norm(a):return tuple(x%Q for x in a) if Q else tuple(a)
    def add(a,b):return norm(x+y for x,y in zip(a,b))
    def neg(a):return norm(-x for x in a)
    def product(x,y):
        a,b,c,d=x;e,f,g,h=y
        return norm([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h])
    r=random.Random(652023);A=[norm(r.randrange(-3,4) for j in range(4)) for i in range(49)];B=[norm(r.randrange(-3,4) for j in range(4)) for i in range(63)]
    assert any(product(a,b)!=product(b,a) for a,b in zip(A,B))
    def msum(xs):
        a=zero
        for x in xs:a=add(a,x)
        return a
    C=[msum(product(A[i*7+j],B[j*9+k]) for j in range(7)) for i in range(7) for k in range(9)]
    e=norm((3,0,0,3));f=norm((2,0,4,0));g=norm((1,1,1,4))
    cases=[{}, {0:e,191:f}, {313:e,320:f}, {313:e,399:f}, {12:g,399:f}, {55:f,480:g}, {313:e,314:neg(e)}, {312:e,313:f}, {300:e,301:f}]
    report=[]
    for wrong in cases:
        count=[0]
        def faulty(x,y):
            j=count[0];count[0]+=1
            return add(product(x,y),wrong.get(j,zero))
        got=correct(A,B,faulty,add,neg,zero)
        assert C==got and count[0]<=481,(Q,wrong,count)
        report.append(count[0])
    assert report[0]==390 and 481 in report
    return report
if __name__=='__main__':print(json.dumps({'integer_block_runs':exercise(0),'Z6_block_runs':exercise(6)},indent=2))
