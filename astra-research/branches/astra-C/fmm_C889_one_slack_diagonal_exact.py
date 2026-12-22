"""Exhaustive exact one-slack control, not a proof of C889."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import comb

def atom(n, a, b, c):
    return sum(1 << (i*n*n+j*n+k)
               for i,j,k in product(range(n), repeat=3)
               if (a>>i)&(b>>j)&(c>>k)&1)

def census(n):
    assert n in (2,3)    # 3- or 4-term census
    atoms=sorted(atom(n,*t) for t in product(range(1,1<<n), repeat=3))
    assert len(set(atoms))==len(atoms)
    diag={atom(n,1<<i,1<<i,1<<i) for i in range(n)}
    target=sum(diag)
    pairs=defaultdict(list)
    for i,j in combinations_with_replacement(range(len(atoms)),2):
        pairs[atoms[i]^atoms[j]].append((i,j))
    assert sum(map(len,pairs.values()))==comb(len(atoms)+1,2)
    if n==2:
        lists=((i,j,k) for k,a in enumerate(atoms)
               for i,j in pairs.get(target^a,()) if j<=k)
    else:
        lists=((i,j,k,l) for s,v in pairs.items()
               for i,j in v for k,l in pairs.get(target^s,()) if j<=k)
    hist=Counter()
    for ix in lists:
        got=0
        for i in ix: got^=atoms[i]
        assert got==target
        lit=len({atoms[i] for i in ix}&diag)
        assert lit>=n-2
        hist[lit]+=1
    assert min(hist)==n-2
    print(f"F2 I{n}: {len(atoms)} atoms, "
          f"{sum(hist.values()):,} nondecreasing exact lists of length {n+1}; "
          f"literal-count histogram {dict(sorted(hist.items()))}.")
for n in (2,3):
    census(n)
