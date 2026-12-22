"""Independent exact Brent-style sparse replay for word lanes + zero-block banks."""
from collections import Counter
from itertools import product

IRRED={1:0b11,2:0b111,3:0b1011}
def mult(a,b,d):
    f=IRRED[d]; c=0
    while b:
        if b&1:c^=a
        a<<=1;b>>=1
        if a>>d:a^=f
    return c

def words(m,w):
    d=m.bit_length()-1
    assert 2<=w<=m+1
    return [tuple(mult(a,t,d)^b for t in range(w-1))
            for a,b in product(range(m),repeat=2)]

def code_gates(rows,cols,W,w):
    k=len(rows); assert len(cols)==k
    shared={}; priv=[]
    for p in range(w-1):
        for v in set(z[p] for z in W):
            S=[i for i in range(k) if W[i][p]==v]
            shared[p,v]=([(rows[i],p,1) for i in S],[(cols[i],p,1) for i in S])
    corrections=[]
    for i in range(k):
        left=[(rows[i],w-1,1)]; right=[(cols[i],w-1,-1)]
        for j in range(k):
            if i==j: continue
            agree=[p for p in range(w-1) if W[i][p]==W[j][p]]
            assert len(agree)<=1
            if agree:
                p=agree[0]
                left.append((rows[j],p,1));right.append((cols[j],p,1))
        priv.append((left,right))
        c=Counter()
        for (u,p,x),(v,q,y) in product(left,right): c[u,p,v,q]-=x*y
        for p in range(w-1):
            u,v=shared[p,W[i][p]]
            for (a,l,x),(b,h,y) in product(u,v): c[a,l,b,h]+=x*y
        c=Counter({z:v for z,v in c.items() if v})
        i_diag={z:v for z,v in c.items() if rows.index(z[0])==cols.index(z[2])}
        assert i_diag=={(rows[i],j,cols[i],j):1 for j in range(w)}
        errors={z:v for z,v in c.items() if z not in i_diag}
        assert all(abs(v)==1 for v in errors.values())
        corrections.append(errors)
    return shared,priv,corrections

def local():
    for m,w in ((2,2),(2,3),(4,4),(4,5),(8,8),(8,9)):
        W=words(m,w);k=m*m
        P,Q,E=code_gates(list(range(k)),list(range(k)),W,w)
        assert len(P)==(w-1)*m and len(Q)==k
        print(f"local m={m}, w={w}, {k} outputs: exact diagonal and {sum(map(len,E))} unit cross coefficients; {len(P)+len(Q)} private/shared")

def geometry(L,D,code,w,replay):
    R=1<<D; n=R**L; mask=R-1
    def coords(t):return [(t>>(D*i))&mask for i in range(L)]
    def lift(t,lam):return sum(u<<(D*i) for i,u in enumerate(coords(t)) if (lam>>i)&1)
    dmin=min(v.bit_count() for v in code if v)
    S={t for t in range(n) if coords(t).count(0)>=dmin}
    for x,y in product(code,repeat=2): assert x^y in code
    k=len(code);m=int(k**0.5); assert m*m==k
    B=set(); groups=0; covered=bytearray(n*n) if replay else None
    W=words(m,w)
    for t in range(n):
        TT=coords(t)
        if t in S:
            frozen={i for i,u in enumerate(TT) if u==0}
            frozen=set(sorted(frozen)[:dmin])
            avail=[1<<(D*i+j) for i in range(L) if i not in frozen for j in range(D)]
            assert len(avail)>=k.bit_length()-1
            vectors=avail[:k.bit_length()-1]
            H=[sum(a for j,a in enumerate(vectors) if u>>j&1) for u in range(k)]
        else:
            H=[lift(t,c) for c in code]
        assert len(set(H))==k and all(t^x in S for x in H if x)
        if not replay: continue
        seen=set()
        for a in range(n):
            if a in seen:continue
            rr=[a^x for x in H];cc=[u^t for u in rr]
            assert not seen.intersection(rr);seen.update(rr)
            _,_,E=code_gates(rr,cc,W,w)
            for i,(r,c) in enumerate(zip(rr,cc)):
                assert not covered[r*n+c]
                covered[r*n+c]=1
                for z,coef in E[i].items():
                    assert z[0]^z[2] in S and abs(coef)==1
                    B.add(z)
            groups+=1
        assert len(seen)==n
    if replay:
        assert sum(covered)==n*n and groups*k==n*n
        print(f"full grid n={n}, w={w}: {sum(covered)} physical outputs exact in all signed ring coefficients; used banks {len(B)} / {n*len(S)*w*w}; groups {groups}")
    print(f"zero-block pool L={L}, D={D}, dmin={dmin}: {n} target differences certified, k={k}, S={len(S)}; bound R={n*n*(k+(w-1)*m)//k+n*len(S)*w*w}")

local()
geometry(3,2,(0,3,5,6),3,True)
geometry(4,3,(0,3,12,15),3,False)
