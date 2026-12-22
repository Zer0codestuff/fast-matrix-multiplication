from random import Random

def test(q):
    n=q*q
    rows=[]
    for a in range(q):
        for b in range(q):
            rows.append(sum(1 << (x*q+(a*x+b)%q) for x in range(q)))
    assert all((rows[i] & rows[j]).bit_count() <= 1
               for i in range(n) for j in range(i))
    assert sum(r.bit_count() for r in rows) == q**3
    rng=Random(908+q)
    if q <= 3:
        pairs=((i,j) for i in range(1,1<<n) for j in range(1,1<<n))
    else:
        pairs=((rng.randrange(1,1<<n),rng.randrange(1,1<<n))
               for _ in range(10000))
    rect=checks=stars=0
    best=(0,0,1)
    for i,j in pairs:
        m=i.bit_count()
        nn=j.bit_count()
        e=sum((rows[k]&j).bit_count() for k in range(n) if (i>>k)&1)
        M,N=max(m,nn),min(m,nn)
        assert e*(e-M) <= M*N*(N-1)
        if e==m*nn:
            assert N==1
            stars+=1
        rect+=1
        for h in (1,2,3,4,5,7,9,16,25,32,49):
            r=M*max(N,h)
            z=e*h-r
            assert z<=0 or z*z<=r*r*h
            if N==1:
                assert e*h<=r
            if z>0 and z*z*best[2]>best[0]*r*r*h:
                best=(z*z,(M,N,h,e),r*r*h)
            checks+=1
    print(f"q={q} rectangles={rect:,} charges={checks:,} star={stars:,} max ratio²={best[0]}/{best[2]} at {best[1]}")

for q in (2,3,5,7): test(q)
