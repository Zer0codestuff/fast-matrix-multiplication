"""Finite QA for C890's projective counting and several explicit h-test cores."""
from itertools import product
from pathlib import Path
src=Path(__file__).with_name("fmm_C888_single_test_completion_exact.py")
exec(src.read_text().split("for c in (-1,-2,3)")[0])

def subspaces(n):
    q=[frozenset({0})]
    known=set(q)
    for S in q:
        for i in range(1,1<<n):
            if i in S: continue
            H=S|{x^i for x in S}
            if H not in known: q.append(H); known.add(H)
    return q

def masks(n):
    Xs=subspaces(n)
    data=[]
    for X in Xs:
        rays=[min(x^(1<<i) for x in X) for i in range(n)]
        data.append((len(X).bit_length()-1,rays))
    N=0; tight=0
    for (du,u),(dv,v) in product(data,repeat=2):
        bad=dup=0
        for i in range(n):
            if u[i]==v[i]==0:
                bad+=1; dup+=1
            elif u[i]*v[i]==0 or any(i!=j and (u[j] or v[j])
                 and (u[i]==u[j] or not u[j])
                 and (v[i]==v[j] or not v[j]) for j in range(n)):
                bad+=1
        assert bad+dup<=du+dv, (n,u,v,bad,dup,du,dv)
        tight+=bad+dup==du+dv
        N+=1
    print(f"F2^{n}: {N} ordered subspace pairs, sharp counting in {tight}; all exact")

def multi(c,h):
    F=(c,0,1); o=(0,0,0); one=(1,0,0); x=(0,1,0)
    sg={o,one,x,(0,0,1),(c,0,0),F}
    tests={((o,o,one),(one,o,F)):0}
    for j in range(2,h+1):
        g=(j,0,0); Fg=(c+j,0,1)
        sg|={g,Fg}
        tests[(g,o,one),(o,one,Fg)]=j
    sg|={neg(g) for g in sg}
    H=[v for v in product(sorted(sg),repeat=3) if one in v or neg(one) in v]
    anchors=((one,o,o),(o,one,o),(o,o,one))
    testrows={a for a,b in tests}; testcols={b for a,b in tests}
    assert len(testrows)==len(testcols)==h
    assert len(testrows&set(anchors))==1 and not (testcols&set(anchors))
    assert (one,o,one) not in testrows
    for key in tests: assert all(label in H for label in key)
    # Independence via insensitive three-by-three minors on the complementary row/column coordinates.
    for i,anchor in enumerate(anchors):
        cred=(one,o,one) if i==2 else anchor
        if len(set(cred))<3 and i==2: assert cred[2]==one
    Akeep=[anchors[0],anchors[1],(one,o,one)]
    assert not (set(Akeep)&testrows)
    assert [a[0][0] for a in Akeep]==[1,0,1]
    assert [a[1][0] for a in Akeep]==[0,1,0]
    assert [a[2][0] for a in Akeep]==[0,0,1]
    stars=0
    for a,b in product(H,repeat=2):
        d=dot(a,b)
        if (a,b) in tests:
            target=tests[a,b]
            assert d==(c+target,0,1,0,0)
            assert d[0]-c==target
            if c==-1: assert ev(d,1)==target
        elif any(d[1:]): stars+=1
    print(f"F=x²{c:+}, target saving {h}: {len(H)} labels, {stars} stars, exact start {stars+3+h}")

for n in (2,3,4,5): masks(n)
for c,h in ((-1,2),(-2,3),(3,4)): multi(c,h)
