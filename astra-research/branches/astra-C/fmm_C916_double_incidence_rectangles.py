from itertools import product

def run(q):
    labels=list(product(range(q),repeat=2))
    P={a:tuple((x,(a[0]*x+a[1])%q) for x in range(q)) for a in labels}
    L={x:tuple((a,(x[1]-a*x[0])%q) for a in range(q)) for x in labels}
    maxv=q**4
    idx=lambda a:a[0]*q+a[1]
    row_seen=bytearray(maxv)
    col_seen=bytearray(maxv)
    owner_a=[-1]*maxv
    owner_b=[-1]*maxv
    blocks=0; checked=0
    for a,b,y in product(range(q),repeat=3):
        ell1,p2=(a,b),(a,y)
        rs=tuple((ell1,ell2) for ell2 in L[p2])
        cs=tuple((p1,p2) for p1 in P[ell1])
        for ell1p,ell2 in rs:
            r=idx(ell1p)*q**2+idx(ell2)
            assert not row_seen[r]
            row_seen[r]=1;owner_a[r]=blocks
        for p1,p2p in cs:
            c=idx(p1)*q**2+idx(p2p)
            assert not col_seen[c]
            col_seen[c]=1;owner_b[c]=blocks
        for (u,v),(x,y) in product(rs,cs):
            assert x[1]==(u[0]*x[0]+u[1])%q
            assert y[1]==(v[0]*y[0]+v[1])%q
            checked+=1
        blocks+=1
    assert all(row_seen) and all(col_seen)
    kept=0
    for ell1,ell2 in product(labels,repeat=2):
        r=idx(ell1)*q**2+idx(ell2)
        for p1,p2 in product(P[ell1],P[ell2]):
            c=idx(p1)*q**2+idx(p2)
            if owner_a[r]==owner_b[c]:kept+=1
    assert checked==kept==q**5 and blocks==q**3
    print(f"q={q} blocks={blocks} disjoint rows={sum(row_seen)} cols={sum(col_seen)} retained={checked} off-block dropped={q**6-kept}")
for q in (2,3,5,7,11):run(q)
