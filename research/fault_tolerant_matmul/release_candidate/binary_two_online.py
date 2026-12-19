"""Characteristic-two exact multiplication with at most two wrong bilinear products."""
from binary_two_verify import basis_data,read,unpack,sig,parity
from verify import D,U,V,W
from itertools import combinations
from functools import lru_cache
import random,json
@lru_cache(None)
def tables():
    n,worst,prefix,roots,nodes=read('binary-two-char2.txt');assert n==10 and worst==16
    ws,_=basis_data();h10={};h11={}
    for v in ws+[0]*11:
        if v:
            a=sig(prefix[:10],v);b=sig(prefix,v)
        else:
            j=next(i for i in range(11) if (1<<i) not in h11)
            b=1<<j;a=b&1023
        if a:h10.setdefault(a,[]).append(v)
        assert b not in h11
        h11[b]=v
    return prefix,roots,nodes,ws,h10,h11
def correct(A,B,mul,add,zero):
    """Flat row-major input and output. Only mul is allowed to fail; add and equality are exact."""
    assert len(A)==49 and len(B)==63
    prefix,roots,nodes,ws,h10,h11=tables()
    def lin(cs,xs):
        v=zero
        for c,x in zip(cs,xs):
            if c&1:v=add(v,x)
        return v
    prod=[mul(lin(u,A),lin(v,B)) for u,v in zip(U,V)]
    C=[lin([w[k] for w in W],prod) for k in range(63)]
    def probe(q):
        a,b=unpack(q)
        sv=zero
        for j in range(7):
            x=lin([a>>i for i in range(7)],A[j::7]);y=lin([b>>k for k in range(9)],B[9*j:9*j+9]);sv=add(sv,mul(x,y))
        return add(sv,lin([q>>k for k in range(63)],C))
    def repair(xs):
        val=C.copy()
        for w,e in xs:
            for j in range(63):
                if (w>>j)&1:val[j]=add(val[j],e)
        return [val[7*k+i] for i in range(7) for k in range(9)]
    s=[probe(q) for q in prefix[:10]]
    basis=[]
    for v in s:
        if v==zero or any(v==u for u in basis):continue
        if len(basis)==2:
            assert v==add(*basis)
        else:basis.append(v)
    if len(basis)==2:
        # Both faults are already spent. Use the clean eleventh probe to obtain
        # three possible projective signatures with no collisions.
        s.append(probe(prefix[10]))
        e,f=basis;g=add(e,f);values=[zero,e,f,g]
        ids=[]
        for w in s:ids.append(next(j for j,v in enumerate(values) if v==w))
        X=sum((u&1)<<j for j,u in enumerate(ids));Y=sum((u>>1)<<j for j,u in enumerate(ids))
        pattern=[c for c in (X,Y,X^Y) if c in h11]
        candidates=set()
        for a,b in combinations(pattern,2):
            for x in (1,2,3):
                for y in (1,2,3):
                    if x==y:continue
                    p=(a if x&1 else 0)^(b if y&1 else 0);q=(a if x&2 else 0)^(b if y&2 else 0)
                    if (p,q)==(X,Y):
                        v,h=h11[a],h11[b]
                        candidates.add(((v if x&1 else 0)^(h if y&1 else 0),(v if x&2 else 0)^(h if y&2 else 0)))
        assert 1<=len(candidates)<=3
        while len(candidates)>1:
            for j in range(63):
                bits=lambda x:((x[0]>>j)&1)+2*((x[1]>>j)&1)
                if len({bits(c) for c in candidates})>1:break
            else:raise AssertionError
            got=probe(1<<j);candidates={c for c in candidates if values[bits(c)]==got}
            assert candidates
        a,b=candidates.pop()
        return repair([(a,e),(b,f)])
    e=basis[0] if basis else zero
    sc=sum(int(v!=zero)<<j for j,v in enumerate(s))
    match=h10.get(sc,[]);node=roots[sc];first=None;first_q=None
    while nodes[node][0]:
        q,z,o,_=nodes[node];v=probe(q)
        if e==zero and v!=zero:
            e=v
        if v==zero or v==e:
            bit=int(v!=zero)
            if first is None:first,first_q=bit,q
            node=(z,o)[bit]
            continue
        if sc==0:
            # There was no visible prefix fault. The first nonzero scalar
            # observation and this independent one must both be check faults.
            return repair([])
        if len(match)==1:
            return repair([(match[0],e)])
        assert len(match)==2
        a,b=match
        if first is None:
            # Either two independent faults were hidden in the one collided
            # signature, or a single earlier fault and this wrong checksum.
            assert parity(q&(a^b))
            again=probe(q)
            if again==v:
                E=v if parity(q&a) else add(e,v)
                return repair([(a,E),(b,add(e,E))])
            assert again==zero or again==e
            first,first_q=int(again!=zero),q
        assert first_q is not None and parity(first_q&(a^b))
        return repair([(a if parity(first_q&a)==first else b,e)])
    p,z,o,out=nodes[node];assert not p
    if e==zero:assert not out
    return repair([(out,e)])
def m2(a,b):
    v=0
    for i in range(2):
        for k in range(2):
            v|=sum(((a>>(2*i+j))&1)*((b>>(2*j+k))&1) for j in range(2))%2<<(2*i+k)
    return v
def exercise():
    p,roots,nodes,ws,h10,h11=tables()
    rng=random.Random(652023);A=[rng.randrange(16) for _ in range(49)];B=[rng.randrange(16) for _ in range(63)]
    assert any(m2(a,b)!=m2(b,a) for a,b in zip(A,B))
    def ls(xs):
        v=0
        for x in xs:v^=x
        return v
    C=[ls(m2(A[7*i+j],B[9*j+k]) for j in range(7)) for i in range(7) for k in range(9)]
    at={}
    for i,w in enumerate(W):
        v=sum((x&1)<<j for j,x in enumerate(w));at[v]=i
    def gl(x,y):
        d=x^y;k=10;node=roots[sig(p[:10],d)]
        while nodes[node][0]:
            q,z,u,_=nodes[node];node=(z,u)[parity(q&d)];k+=1
        return k
    x,y=next((x,y) for x,y in combinations(ws,2) if gl(x,y)==16)
    a,b=next(v for v in h10.values() if len(v)==2)
    u=next(v for q,vv in h10.items() for v in vv if v and q!=sig(p[:10],a))
    fcts=[
      ('clean',{}),('scalar-worst',{at[x]:5,at[y]:5}),
      ('different-prefix-independent',{at[a]:5,at[u]:3}),
      ('collided-prefix-independent',{at[a]:5,at[b]:3}),
      ('collided-prefix-first-adaptive-fault',{at[a]:5,383:3}),
      ('collided-prefix-second-adaptive-fault',{at[b]:5,390:3}),
      ('two-pure-adaptive-faults',{383:5,390:3}),
      ('two-prefix-check-faults',{313:5,320:3})]
    report={}
    for name,f in fcts:
        count=[0]
        def faulty(a,b):
            j=count[0];count[0]+=1
            return m2(a,b)^f.get(j,0)
        got=correct(A,B,faulty,int.__xor__,0)
        assert got==C,(name,count)
        assert count[0]<=425
        report[name]=count[0]
    assert report['scalar-worst']==425 and report['clean']==390
    return report
if __name__=='__main__':print(json.dumps({'noncommutative_2x2_F2_products':exercise()},indent=2))
